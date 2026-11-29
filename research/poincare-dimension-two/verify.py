"""Rebuild the full dimension-two proof in an empty directory under the pinned Lake environment."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DESK = HERE.parents[1]
DESK_REV = "31f05f59d63780006265a22057c1cb6de50719c9"
SURFACES_REV = "e3c7230fe78d7b056a415d9ecae6f77887046b32"
FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PROBLEM = "PoincareConjecture.poincare_conjecture.variants.dimension_two"
REDUCTION = "OMAReductions.R_" + PROBLEM.replace(".", "_")


def source(repo, revision, name):
    return subprocess.check_output(["git", "-C", repo, "show", f"{revision}:{name}"]).decode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("classification_checkout", type=Path)
    args = parser.parse_args()
    fc = Path.cwd()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if head != FC_REV or not os.environ.get("LEAN_PATH"):
        parser.error("Run under lake env in the pinned Formal Conjectures checkout.")
    if "version 4.33.1" not in subprocess.check_output(["lean", "--version"], text=True):
        parser.error("Lean 4.33.1 is required.")
    search_paths = [str((fc / p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="poincare-build-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *search_paths]))
        surface_modules = (HERE / "surface-modules.txt").read_text().splitlines()

        def path(module, suffix):
            return work.joinpath(*module.split(".")).with_suffix(suffix)

        def put(module, content):
            target = path(module, ".lean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content)

        for module in surface_modules:
            rel = path(module, ".lean").relative_to(work)
            put(module, source(args.classification_checkout, SURFACES_REV, rel))
        subprocess.run(["patch", "-p1", "-i", HERE / "surfaces-4.33.1.patch"], cwd=work, check=True)

        for step in ["R1", "R1.H4.R4"]:
            put(REDUCTION + "_" + step.replace(".", "_"),
                source(DESK, DESK_REV, f"reductions/{PROBLEM}.{step}.lean"))
        for n in (1, 2, 3):
            text = source(DESK, DESK_REV, f"proofs/{PROBLEM}.R1.H{n}.lean")
            text = text.replace("Poincare.Topology", f"SurfaceInput{n}.Topology")
            text = text.replace("theorem OMA.solution", f"theorem SurfaceProof.input{n}")
            if n == 1:
                text = text.replace("IntegralComparison", "SurfaceInput1Comparison")
            put(f"SurfaceInput{n}", text)
        disk = source(DESK, DESK_REV, f"proofs/{PROBLEM}.R1.H4.R4.H3.lean")
        put("Disk", disk.replace("theorem OMA.solution", "theorem OMA.polygonDiskExclusion"))
        for file in HERE.glob("*.lean"):
            shutil.copyfile(file, work / file.name)

        def build(module, options=()):
            print(f"Checking {module}", flush=True)
            cmd = ["lean", *options, "-o", path(module, ".olean"), path(module, ".lean").relative_to(work)]
            result = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            if result.returncode:
                raise SystemExit(result.stdout)
            return result.stdout

        for module in surface_modules:
            build(module, ["-Dbackward.isDefEq.respectTransparency=false", "-DrelaxedAutoImplicit=false",
                           "-DmaxSynthPendingDepth=3"])
        for module in [REDUCTION + "_R1", REDUCTION + "_R1_H4_R4", "SurfaceInput1", "SurfaceInput2",
                       "SurfaceInput3", "Remaining", "Disk", "Polygon", "ClassificationAdapter",
                       "SingleInput", "PublishedBridge"]:
            build(module)
        report = build("FullPoincare")
        print(report, flush=True)
        match = re.search(r"'dimensionTwoPoincare' depends on axioms: \[([^\]]*)\]", report)
        if not match or set(match[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Axiom audit failed")
        subprocess.run(["leanchecker", "-v", "FullPoincare"], cwd=work, env=env, check=True)


if __name__ == "__main__":
    main()
