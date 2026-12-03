"""Regression tests for recursive proof source scanning."""

from contextlib import redirect_stderr
import io
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from check_proof_sources import check


class ProofSourceScanTests(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.umbrella = self.root / "FormalSystem.lean"
        self.umbrella.write_text("import FormalSystem.Nested.Basic\n", encoding="utf-8")
        self.module = self.root / "FormalSystem" / "Nested" / "Basic.lean"
        self.module.parent.mkdir(parents=True)
        self.module.write_text("theorem good : True := True.intro\n", encoding="utf-8")

    def result(self):
        with redirect_stderr(io.StringIO()) as output:
            status = check(self.root)
        return status, output.getvalue()

    def test_clean_nested_module(self):
        self.assertEqual(self.result()[0], 0)

    def test_forbidden_tokens_in_nested_source(self):
        for token in ("sorry", "admit", "sorryAx", "axiom", "native_decide"):
            with self.subTest(token=token):
                self.module.write_text(token + "\n", encoding="utf-8")
                status, message = self.result()
                self.assertEqual(status, 1)
                self.assertIn("FormalSystem/Nested/Basic.lean:1:", message)

    def test_umbrella_is_scanned(self):
        self.umbrella.write_text("sorry\n", encoding="utf-8")
        self.assertEqual(self.result()[0], 1)

    def test_flat_source_is_scanned(self):
        (self.root / "FormalSystem" / "Flat.lean").write_text(
            "sorry\n", encoding="utf-8"
        )
        self.assertEqual(self.result()[0], 1)

    def test_word_boundaries(self):
        self.module.write_text("def sorryFree := True\n", encoding="utf-8")
        self.assertEqual(self.result()[0], 0)

    def test_missing_umbrella_fails_closed(self):
        self.umbrella.unlink()
        self.assertEqual(self.result()[0], 2)

    def test_empty_library_fails_closed(self):
        self.module.unlink()
        self.assertEqual(self.result()[0], 2)

    def test_missing_library_fails_closed(self):
        self.module.unlink()
        self.module.parent.rmdir()
        self.module.parent.parent.rmdir()
        self.assertEqual(self.result()[0], 2)

    def test_invalid_utf8_fails_closed(self):
        self.module.write_bytes(b"\xff")
        self.assertEqual(self.result()[0], 2)

    def test_traversal_error_fails_closed(self):
        def broken_walk(path, *, onerror):
            onerror(PermissionError("unreadable nested directory"))
        with patch("check_proof_sources.os.walk", side_effect=broken_walk):
            self.assertEqual(self.result()[0], 2)


if __name__ == "__main__":
    unittest.main()
