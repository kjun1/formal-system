#!/usr/bin/env python3
"""Reject forbidden proof tokens throughout the library source tree."""

import os
from pathlib import Path
import re
import sys

FORBIDDEN = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide)\b")


def raise_walk_error(error: OSError) -> None:
    raise error


def library_sources(root: Path):
    """Enumerate the umbrella and nested Lean modules, failing on scan errors."""
    yield root / "FormalSystem.lean"
    library = root / "FormalSystem"
    if not library.is_dir() or library.is_symlink():
        raise OSError(f"Missing or invalid library directory: {library}")
    found = False
    for directory, dirs, files in os.walk(library, onerror=raise_walk_error):
        for name in dirs:
            path = Path(directory) / name
            if path.is_symlink():
                raise OSError(f"Cannot scan symlinked directory: {path}")
        for name in sorted(files):
            if name.endswith(".lean"):
                path = Path(directory) / name
                if not path.is_file() or path.is_symlink():
                    raise OSError(f"Invalid Lean source: {path}")
                found = True
                yield path
    if not found:
        raise OSError(f"No Lean modules in {library}")


def violations(root: Path):
    for path in library_sources(root):
        for number, line in enumerate(
            path.read_text(encoding="utf-8").splitlines(), start=1
        ):
            if FORBIDDEN.search(line):
                yield f"{path.relative_to(root)}:{number}:{line}"


def check(root: Path) -> int:
    try:
        errors = list(violations(root))
    except (OSError, UnicodeError) as error:
        print(f"Proof source scan failed: {error}", file=sys.stderr)
        return 2
    for error in errors:
        print(error, file=sys.stderr)
    if errors:
        print("Unapproved proof placeholder or axiom", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(check(Path(__file__).resolve().parents[1]))
