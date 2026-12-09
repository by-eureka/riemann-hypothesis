"""Tests for the stock compiler and cache pins used by the helper scripts."""
import copy
from contextlib import redirect_stdout
import importlib.util
import io
import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "cache-settings.py"
SEEDED = "leanprover/lean4:v4.33.1"
NEW_RELEASE = "leanprover/lean4:v4.36.0"


def load(path):
    spec = importlib.util.spec_from_file_location("test_cache_settings_subject", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


settings = load(SCRIPT)


class CacheSettingsTests(unittest.TestCase):
    def isolated_loader(self, document):
        with patch.object(Path, "read_text", return_value=json.dumps(document)):
            return load(SCRIPT)

    def test_schema_and_active_toolchain_have_the_expected_shape(self):
        for document in [
            [],
            {**settings.CONFIG, "schema": True},
            {**settings.CONFIG, "schema": 2},
            {**settings.CONFIG, "toolchains": None},
            {**settings.CONFIG, "active_toolchain": []},
            {**settings.CONFIG, "active_toolchain": "missing"},
        ]:
            with self.subTest(document=document):
                with self.assertRaisesRegex(ValueError, "invalid trusted cache baseline configuration"):
                    self.isolated_loader(document)

    def test_pins_identify_the_stock_release_and_validated_cache(self):
        module = self.isolated_loader({**settings.CONFIG, "active_toolchain": SEEDED})
        old = module.for_toolchain(SEEDED)
        self.assertEqual(old.TOOLCHAIN_DIR, "leanprover--lean4---v4.33.1")
        self.assertEqual(old.VERSION, "4.33.1")
        self.assertEqual(module.require_baseline(), module.CONFIG["toolchains"][SEEDED]["baseline"])
        self.assertEqual(old.REVISION, old.BASELINE["revision"])
        self.assertEqual(old.MAP_SHA, old.BASELINE["map_sha256"])
        self.assertEqual(old.MANIFEST_SHA, old.BASELINE["manifest_sha256"])
        with self.assertRaisesRegex(ValueError, "approved stock toolchain"):
            settings.for_toolchain("leanprover/lean4:nightly")

    def test_bad_pins_fail_before_a_cache_is_selected(self):
        for section, key, expected in [
            (None, "commit", "stock toolchain commit pin"),
            (None, "dependency_manifest_sha256", "dependency manifest pin"),
            ("baseline", "revision", "completed baseline pins"),
            ("baseline", "map_sha256", "completed baseline pins"),
            ("baseline", "manifest_sha256", "completed baseline pins"),
        ]:
            with self.subTest(key=key):
                config = copy.deepcopy(settings.CONFIG)
                entry = config["toolchains"][SEEDED]
                (entry[section] if section else entry)[key] = "invalid"
                with patch.object(settings, "CONFIG", config), self.assertRaisesRegex(ValueError, expected):
                    settings.for_toolchain(SEEDED)

    def test_active_release_without_validated_cache_is_recognized_but_has_no_baseline(self):
        config = copy.deepcopy(settings.CONFIG)
        config["toolchains"][NEW_RELEASE]["baseline"] = None
        module = self.isolated_loader({**config, "active_toolchain": NEW_RELEASE})
        self.assertEqual(module.TOOLCHAIN, NEW_RELEASE)
        self.assertIsNone(module.BASELINE)
        self.assertIsNone(module.REVISION)
        with self.assertRaisesRegex(ValueError, "no completed, validated public cache baseline"):
            module.require_baseline()
        seeded = self.isolated_loader({**config, "active_toolchain": SEEDED})
        with patch.object(seeded, "DEPENDENCIES", None), self.assertRaisesRegex(ValueError, "no completed"):
            seeded.require_baseline()

    def test_cli_uses_the_build_receipt_toolchain_when_supplied(self):
        def run_cli(*args):
            output = io.StringIO()
            with patch.object(sys, "argv", [str(SCRIPT), *args]), redirect_stdout(output):
                runpy.run_path(str(SCRIPT), run_name="__main__")
            return output.getvalue().strip()

        self.assertEqual(run_cli(), settings.TOOLCHAIN)
        with tempfile.TemporaryDirectory() as temp:
            expected = Path(temp) / "expected.json"
            expected.write_text(json.dumps({"toolchain": NEW_RELEASE}))
            self.assertEqual(run_cli("--expected", str(expected)), NEW_RELEASE)
