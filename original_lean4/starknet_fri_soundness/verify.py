#!/usr/bin/env python3
"""Recheck the proof source and audit the axioms of every named theorem."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import time

os.chdir(Path(__file__).resolve().parent)
Path("results").mkdir(exist_ok=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}


def emit(line):
    print(line, flush=True)
    print(line, file=log, flush=True)


def run(*args):
    emit("$ " + " ".join(args))
    start = time.monotonic()
    result = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.stdout:
        emit(result.stdout.rstrip())
    emit(f"exit {result.returncode} in {time.monotonic() - start:.2f}s")
    result.check_returncode()
    return result.stdout


with open("results/verify.log", "w") as log:
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "Fri.lean", "Audit.lean"):
        emit(f"SHA256 {hashlib.sha256(Path(name).read_bytes()).hexdigest()}  {name}")
    source = Path("Fri.lean").read_text()
    audit = Path("Audit.lean").read_text()
    if re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", source + audit):
        raise SystemExit("Unexpected proof shortcut or axiom declaration")
    names = re.findall(r"^theorem (\S+)", source, re.M)
    targets = re.findall(r"^#print axioms (\S+)", audit, re.M)
    if not names or names != [t.split(".")[-1] for t in targets]:
        raise SystemExit("Audit.lean must cover each theorem in source order")
    emit(f"{len(names)} theorems, no placeholders or local axioms")
    run("lake", "--version")
    run("lake", "env", "lean", "--version")
    run("lake", "build")
    run("lake", "env", "lean", "-DwarningAsError=true", "Fri.lean")
    output = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
    entries = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    if sorted(name for name, _ in entries) != sorted(targets):
        raise SystemExit("Missing or unexpected axiom reports")
    used = {a.strip() for _, deps in entries for a in deps.split(",") if a.strip()}
    if used - allowed:
        raise SystemExit(f"Unexpected axioms {used - allowed}")
    emit(f"PASS  {len(entries)} axiom reports checked. Dependencies: {', '.join(sorted(used))}")
