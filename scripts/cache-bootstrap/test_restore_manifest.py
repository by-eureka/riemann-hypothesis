"""Unit tests for metadata validation before invoking stock leantar."""
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).resolve().parents[1] / "restore-cache.py"
SPEC = importlib.util.spec_from_file_location("test_restore_manifest_subject", SCRIPT)
restore = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(restore)


def compress(rows):
    return gzip.compress("".join(json.dumps(row) + "\n" for row in rows).encode(), mtime=0)


class RestoreManifestTests(unittest.TestCase):
    def setUp(self):
        self.header = {**restore.HEADER, "modules": 1}
        self.row = ["Math.α", "1" * 16, "2" * 16 + ".ltar", "3" * 64]

    def read(self, records, header=None):
        contents = compress(records)
        with patch.multiple(restore, HEADER=self.header if header is None else header,
                            MANIFEST_SHA256=hashlib.sha256(contents).hexdigest()):
            return restore.manifest_rows(contents)

    def test_unicode_module_and_exact_hashes_are_preserved(self):
        self.assertEqual(self.read([self.header, self.row]), [self.row])
        with self.assertRaisesRegex(ValueError, "manifest SHA256 mismatch"):
            restore.manifest_rows(compress([self.header, self.row]))

    def test_manifest_header_and_count_must_match_the_published_metadata(self):
        for records, detail in [
            ([], "metadata mismatch"),
            ([{**self.header, "schema": 2}, self.row], "metadata mismatch"),
            ([self.header], "incomplete bootstrap manifest"),
        ]:
            with self.subTest(detail=detail), self.assertRaisesRegex(ValueError, detail):
                self.read(records)

    def test_module_records_must_have_the_expected_fields_and_encoding(self):
        for row in [
            {"name": self.row[0]},
            self.row[:3],
            [*self.row[:3], 123],
        ]:
            with self.subTest(row=row), self.assertRaisesRegex(ValueError, "invalid bootstrap module record"):
                self.read([self.header, row])
        for index, value in enumerate(["Math.α space", "none", "2" * 16, "different"]):
            row = self.row.copy()
            row[index] = value
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "invalid or duplicate bootstrap module"):
                self.read([self.header, row])
        with self.assertRaisesRegex(ValueError, "invalid or duplicate bootstrap module"):
            self.read([self.header, [*self.row[:2], "invalid.ltar", self.row[3]]])

    def test_duplicate_module_names_are_refused_before_any_restore(self):
        header = {**self.header, "modules": 2}
        with self.assertRaisesRegex(ValueError, "invalid or duplicate bootstrap module"):
            self.read([header, self.row, self.row], header)
