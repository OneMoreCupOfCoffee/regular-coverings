"""Regular covering checks. See REPRODUCTION.md."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys

ROOT = Path(__file__).resolve().parent
EXPORTS = json.loads((ROOT / "checks/exports.json").read_bytes())
PINS = json.loads((ROOT / "notices/sources.json").read_bytes())
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def reports(file, output):
    code = file.read_text(encoding="utf8")
    requested = re.findall(r"^#print axioms\s+(\S+)", code, re.M)
    found = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                       output, re.M)
    require(not re.search(r"\b(sorry|admit|unsafe|native_decide|axiom)\b", code), file.name)
    require((requested or file.name == "Question.lean") and len(requested) == len(found),
            "Missing reports in " + file.name)
    for query, (name, axioms) in zip(requested, found):
        require(("." + name).endswith("." + query), f"Wrong declaration {name} for {query}")
        require({a.strip() for a in axioms.split(",") if a.strip()} <= AXIOMS, name)
    return len(requested)


def replayed(modules, text):
    require(Counter(re.findall(r"^replaying (\S+)", text, re.M)) == Counter(modules),
            "Kernel replay did not cover the requested modules")


def order():
    files = {f.stem: f for f in (ROOT / "formal").glob("*.lean")}
    result = {}

    def visit(name):
        if name in result:
            return
        src = files[name]
        for dep in re.findall(r"^import\s+(\S+)", src.read_text(encoding="utf8"), re.M):
            if dep.split(".")[0] not in {"Mathlib", "Std", "Lean", "Init"}:
                visit(dep)
        result[name] = src

    visit("Seal")
    visit("Minimum")
    require(result == files and len(files) == 14, "Import closure")
    return result


def run(command, cwd, env=None):
    result = subprocess.run(command, cwd=cwd, env=env, encoding="utf8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        raise RuntimeError(f"{command[0]} exited with status {result.returncode}")
    return result.stdout


def binary(key, default=None):
    path = os.getenv(key, default)
    require(path and Path(path).is_absolute() and Path(path).is_file(),
            "Set " + key + " to an absolute executable path")
    return Path(path).resolve()


def environment(dest=None):
    lean = binary("COVER_LEAN")
    checker = binary("COVER_CHECKER", lean.with_name("leanchecker" + lean.suffix))
    math = Path(os.environ["COVER_MATHLIB"])
    require(math.is_absolute(), "Set COVER_MATHLIB to the absolute Mathlib directory")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "GIT_"))}
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    env["GIT_OPTIONAL_LOCKS"] = "0"
    env["LEAN_NUM_THREADS"] = "2"
    version = run([lean, "--version"], ROOT, env).strip()
    require("version 4.34.0" in version and PINS["Lean"]["commit"] in version, version)
    print(version, flush=True)
    libs = [dest] if dest is not None else []
    for name, pin in PINS.items():
        if name == "Lean":
            continue
        repo = math if name == "Mathlib" else math / ".lake/packages" / name
        require(run(["git", "rev-parse", "HEAD"], repo, env).strip() == pin["commit"], name)
        require(not run(["git", "status", "--porcelain", "--untracked-files=no"],
                        repo, env).strip(), "Tracked changes in " + name)
        lib = repo / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    require((math / ".lake/build/lib/lean/Mathlib").is_dir(), "Prepare Mathlib first")
    env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
    print("Compiler and dependency commits match.", flush=True)
    return lean, checker, env, version


def fresh(out):
    require(not out.is_relative_to(ROOT), "Choose a new directory outside the supplement")
    out.mkdir(parents=True, exist_ok=False)


def save(file, text):
    file.write_text(text, encoding="utf8", newline="\n")


def rebuild(order, out):
    lean, checker, env, version = environment(out)
    fresh(out)
    options = ["-j2", "-DwarningAsError=true"]
    log = dict(files={}, kernel=[], options=options, lean=version, dependencies=PINS,
               executables={p.name: digest(p) for p in [lean, checker]})
    for num, (name, f) in enumerate(order.items(), 1):
        print(f"{num}/{len(order)} {name}", flush=True)
        obj = out / (name + ".olean")
        output = run([lean, *options, "-o", obj, f.name], f.parent, env)
        log["files"][f.name] = dict(sha256=digest(f), object=digest(obj), output=output,
                                    checks=reports(f, output))
    for start in range(0, len(order), 8):
        group = list(order)[start:start + 8]
        print("Kernel replay through", group[-1], flush=True)
        output = run([checker, "-v", *group], out, env)
        replayed(group, output)
        log["kernel"].append(dict(modules=group, text=output))
    require(sum(v["checks"] for v in log["files"].values()) == 41, "Report total")
    save(out / "rebuild.json", json.dumps(log, ensure_ascii=False, indent=2) + "\n")
    validate_build(out)
    print("Compiled and replayed 14 modules with 41 axiom reports.", flush=True)


def validate_build(path, objects=True):
    log = json.loads((path / "rebuild.json").read_bytes())
    require(log["dependencies"] == PINS and PINS["Lean"]["commit"] in log["lean"],
            "Build version")
    modules = order()
    require({f.name for f in modules.values()} == set(log["files"]), "Build inventory")
    total = 0
    for name, f in modules.items():
        row = log["files"][f.name]
        require(row["sha256"] == digest(f), "Source digest " + name)
        if objects:
            require(row["object"] == digest(path / (name + ".olean")), "Object digest " + name)
        count = reports(f, row["output"])
        require(count == row["checks"], "Report count " + name)
        total += count
    require(total == 41, "Report total")
    seen = []
    for group in log["kernel"]:
        replayed(group["modules"], group["text"])
        seen.extend(group["modules"])
    require(Counter(seen) == Counter(modules.keys()), "Kernel inventory")


def validate_text(path, spec):
    text = path.read_text(encoding="utf8").strip()
    require(hashlib.sha256(text.encode()).hexdigest() == spec["readback_sha256"],
            "Readback differs")
    for name in spec["roots"]:
        require(re.search(r"^theorem " + re.escape(name) + r"\b", text, re.M),
                "Missing theorem " + name)


def audit(evidence):
    modules = order()
    for manifest in (ROOT / "SHA256SUMS", ROOT / "CHECKSUMS.txt"):
        if manifest.is_file():
            seen = set()
            for line in manifest.read_text(encoding="utf-8-sig").splitlines():
                if not line.strip() or line.startswith("#"):
                    continue
                h, name = line.split(None, 1)
                file = (ROOT / name.lstrip("*")).resolve()
                require(file.is_relative_to(ROOT) and file not in seen, name)
                require(h.lower() == digest(file), "Checksum mismatch " + name)
                seen.add(file)
            require(set(modules.values()) <= seen, "Manifest omits Lean sources")
            print("Verified", manifest.name)
    print("14 modules in the combined import closure.")
    if evidence is not None:
        validate_build(evidence, objects=False)
        for name, spec in EXPORTS.items():
            directory = evidence / name
            require(digest(directory / "proof.ndjson") == spec["sha256"], name)
            require(json.loads((directory / "nanoda.json").read_bytes()) == spec["config"],
                    "Unexpected reader settings")
            validate_text(directory / "readback.txt", spec)
        print("Recorded compiler reports, kernel inventory, exports and readbacks agree.")


def invalidate(copy, target):
    """Replace the final proof by its type in a disposable copy."""
    namespace, short = target.split(".")
    prefixes, names = set(), set()
    with copy.open("rb") as f:
        for line in f:
            if namespace.encode() not in line and short.encode() not in line:
                continue
            record = json.loads(line)
            name = record.get("str")
            if name == {"pre": 0, "str": namespace}:
                prefixes.add(record["in"])
            if isinstance(name, dict) and name["pre"] in prefixes and name["str"] == short:
                names.add(record["in"])
    with copy.open("r+b") as f:
        f.seek(max(0, copy.stat().st_size - 65536))
        tail = f.read()
        raw = tail.rstrip().splitlines()[-1]
        last = json.loads(raw)
        require("thm" in last and last["thm"]["name"] in names, "Expected " + target)
        require(last["thm"]["value"] != last["thm"]["type"], "Control already invalid")
        last["thm"]["value"] = last["thm"]["type"]
        f.seek(-len(tail) + tail.rfind(raw), 2)
        f.write(json.dumps(last, separators=(",", ":")).encode() + b"\n")
        f.truncate()


def nanoda(out, evidence, rebuilt):
    exe = binary("COVER_NANODA")
    if rebuilt is not None:
        validate_build(rebuilt)
        exporter = binary("COVER_EXPORTER")
        _, _, env, _ = environment(rebuilt)
    else:
        require(evidence is not None, "Use the supplement or --rebuilt")
    fresh(out)
    for name, spec in EXPORTS.items():
        folder = out / name
        folder.mkdir()
        proof = folder / "proof.ndjson"
        log = {"nanoda_sha256": digest(exe), "roots": spec["roots"]}
        if rebuilt is None:
            shutil.copyfile(evidence / name / "proof.ndjson", proof)
        else:
            with proof.open("xb") as stream:
                subprocess.run([exporter, spec["module"], "--", *spec["roots"]], cwd=rebuilt,
                               env=env, stdout=stream, check=True)
            log["exporter_sha256"] = digest(exporter)
        log["proof_sha256"] = digest(proof)
        print(name, log["proof_sha256"], flush=True)
        require(log["proof_sha256"] == spec["sha256"], "Export bytes differ")
        cfg = spec["config"]
        require(set(cfg["permitted_axioms"]) == AXIOMS and cfg["unpermitted_axiom_hard_error"]
                and cfg["export_file_path"] == "proof.ndjson"
                and cfg["pp_output_path"] == "readback.txt", "Unexpected configuration")
        save(folder / "nanoda.json", json.dumps(cfg, indent=2) + "\n")
        (folder / "readback.txt").touch()
        result = run([exe, "nanoda.json"], folder).strip()
        print(result, flush=True)
        require(result == f"Checked {spec['count']} declarations with no errors", result)
        validate_text(folder / "readback.txt", spec)
        log.update(result=result, readback_verified=True)
        target = spec["roots"][-1]
        with tempfile.TemporaryDirectory(dir=folder) as tmp:
            copy = Path(tmp) / "proof.ndjson"
            shutil.copyfile(proof, copy)
            invalidate(copy, target)
            shutil.copyfile(folder / "nanoda.json", Path(tmp) / "nanoda.json")
            (Path(tmp) / "readback.txt").touch()
            failure = subprocess.run([exe, "nanoda.json"], cwd=tmp, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, encoding="utf8", errors="replace",
                                     env=dict(os.environ, RUST_BACKTRACE="0"))
            require(failure.returncode != 0 and "self.def_eq(u, v)" in failure.stdout
                    and "with no errors" not in failure.stdout, "Control did not fail as expected")
            require(digest(proof) == spec["sha256"], "Original changed")
            log["negative_control"] = dict(theorem=target, exit_code=failure.returncode,
                                           failure="self.def_eq(u, v)")
            print("Readback matched. Invalid proof rejected for", target, flush=True)
        save(folder / "check.json", json.dumps(log, indent=2) + "\n")


def lean4lean(rebuilt):
    validate_build(rebuilt)
    _, _, env, _ = environment(rebuilt)
    driver = binary("COVER_LEAN4LEAN")
    text = run([driver], rebuilt, env).strip()
    require(re.fullmatch(r"Review\.certified, fresh replay, [1-9]\d* additions", text), text)
    print(text, flush=True)
    log = dict(driver_sha256=digest(driver), result=text)
    save(rebuilt / "lean4lean.json", json.dumps(log, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(required=True, dest="task")
    check = sub.add_parser("audit", help="Inspect source inventory and recorded checks")
    check.add_argument("--evidence", type=Path)
    sub.add_parser("preflight", help="Check local compiler and dependency versions")
    sub.add_parser("build", help="Rebuild the proofs and replay").add_argument("out", type=Path)
    reader = sub.add_parser("nanoda", help="Check both exports and two negative controls")
    reader.add_argument("out", type=Path)
    origin = reader.add_mutually_exclusive_group()
    origin.add_argument("--rebuilt", type=Path)
    origin.add_argument("--evidence", type=Path)
    sub.add_parser("lean4lean", help="Replay Review.certified").add_argument("rebuilt", type=Path)
    args = parser.parse_args()
    evidence = getattr(args, "evidence", None)
    if evidence is None and (ROOT / "evidence").is_dir():
        evidence = ROOT / "evidence"
    if args.task == "audit":
        audit(evidence)
    elif args.task == "preflight":
        environment()
    elif args.task == "build":
        rebuild(order(), args.out.resolve())
    elif args.task == "nanoda":
        nanoda(args.out.resolve(), evidence, args.rebuilt.resolve() if args.rebuilt else None)
    elif args.task == "lean4lean":
        lean4lean(args.rebuilt.resolve())


if __name__ == "__main__":
    main()
