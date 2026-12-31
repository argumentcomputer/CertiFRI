#!/usr/bin/env python3
"""Build the Akita proof and executable consumers against a trusted local Ix checkout.

Use IXCC_HOST_LOADER for a host-specific ELF interpreter if required.
The consumer binaries and source hashes are local build products. Callers
still need independent verification pins for the artifacts they check.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile


BRIDGE = "IxCCCorrect.Ep1Bridge.CellsShipped"
HERE = Path(__file__).resolve().parent


def require(condition, reason):
    if not condition:
        raise SystemExit(reason)


def check_packages(build, ix):
    manifest = json.loads((build / "lake-manifest.json").read_text())
    expected = {"ix-cc": ix / "IxCC", "ix-ck": ix / "IxCK"}
    packages = manifest["packages"]
    require(len(packages) == len(expected), "Unexpected number of checker packages")
    for package in packages:
        name = package["name"].strip("«»")
        require(package["type"] == "path" and
                (build / package["dir"]).resolve() == expected.pop(name, None),
                f"Unexpected checker dependency {name}")


def imports(directory, name):
    path = directory / "ir" / (name.replace(".", "/") + ".setup.json")
    setup = json.loads(path.read_text())
    require(setup["name"] == name and not setup["plugins"] and not setup["dynlibs"],
            f"Unexpected compiler inputs for {name}")
    return setup["importArts"]


def check_runtime(build, ix, name):
    """Check both the elaboration inputs and the objects linked by Lake."""
    ixcc = ix / "IxCC/.lake/build"
    bridge = imports(ixcc, BRIDGE)
    root = imports(build, name)
    require(set(root) == set(bridge) | {BRIDGE},
            f"Expected precisely the {BRIDGE} import closure in {name}")
    objects = {build / "ir" / f"{name}.c.o.export"}
    for module, artifacts in root.items():
        directory = ix / ".lake/kernel" if module.startswith("IxCK.") else ixcc
        stem = module.replace(".", "/")
        olean = directory / "lib/lean" / (stem + ".olean")
        require(Path(artifacts[0][0]).resolve() == olean,
                f"Unexpected import location for {module}")
        objects.add(directory / "ir" / (stem + ".c.o.export"))
    args = shlex.split((build / "bin" / f"{name}.rsp").read_text())
    linked = [Path(x).resolve() for x in args if x.endswith((".o", ".o.export"))]
    require(len(linked) == len(objects) and set(linked) == objects,
            f"Unexpected linked objects for {name}")
    return len(root)


def build_checkers(ix, out):
    sources = {"VerifyRouteD": ix / "IxCC/tools/VerifyRouteD.lean",
               "CheckPublic": HERE / "CheckPublic.lean",
               "CheckAdmission": HERE / "CheckAdmission.lean"}
    toolchain = (HERE.parents[1] / "lean-toolchain").read_bytes()
    for directory in (ix, ix / "IxCC"):
        require((directory / "lean-toolchain").read_bytes() == toolchain,
                f"Lean toolchain mismatch in {directory}")
    env = dict(os.environ, LEAN_NUM_THREADS="2")
    env.pop("LEAN_PATH", None)
    loader = env.get("IXCC_HOST_LOADER")
    if loader:
        require(Path(loader).is_absolute() and Path(loader).is_file() and os.access(loader, os.X_OK),
                "IXCC_HOST_LOADER must be an absolute path to the host ELF interpreter")

    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".native-", dir=out) as temp:
        work = Path(temp)
        (work / "lean-toolchain").write_bytes(toolchain)
        lines = ['name = "akita-checkers"', '[[require]]', 'name = "ix-cc"',
                 "path = " + json.dumps(str(ix / "IxCC"))]
        for name, source in sources.items():
            shutil.copyfile(source, work / source.name)
            lines.extend(['[[lean_exe]]', f'name = "{name}"', f'root = "{name}"'])
            if loader:
                flags = ["-Xlinker", "--dynamic-linker", "-Xlinker", loader]
                lines.append("moreLinkArgs = " + json.dumps(flags))
        (work / "lakefile.toml").write_text("\n".join(lines) + "\n")
        subprocess.run(["lake", "update"], cwd=work, env=env, check=True)
        check_packages(work, ix)
        version = subprocess.check_output(
            ["lake", "env", "lean", "--version"], cwd=work, env=env, text=True
        ).strip()
        release = toolchain.decode().strip().split(":v")[-1]
        require(version.startswith(f"Lean (version {release},"), f"Unexpected toolchain {version}")
        subprocess.run(["lake", "build", *sources], cwd=work, env=env, check=True)

        info = {"toolchain": version, "loader": loader, "checkers": {}}
        build = work / ".lake/build"
        for name, source in sources.items():
            require((work / source.name).read_bytes() == source.read_bytes(),
                    f"Source changed during build of {name}")
            modules = check_runtime(build, ix, name)
            exe = build / "bin" / name
            usage = subprocess.run([exe], capture_output=True, cwd=work, env=env)
            require(usage.returncode == 2, f"{name} failed its CLI usage check")
            info["checkers"][name] = {
                "modules": modules,
                "sourceSHA256": hashlib.sha256(source.read_bytes()).hexdigest(),
                "binarySHA256": hashlib.sha256(exe.read_bytes()).hexdigest(),
            }
        for name in sources:
            (build / "bin" / name).replace(out / name)
        (out / "native-checkers.json").write_text(json.dumps(info, indent=2) + "\n")
        print(f"Built {', '.join(sources)} in {out}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("ix_root", type=Path)
    cli.add_argument("output_dir", type=Path)
    args = cli.parse_args()
    build_checkers(args.ix_root.resolve(strict=True), args.output_dir.resolve())
