"""Replay the proofs using the Lean environment of the pinned formal-conjectures checkout."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


SEVEN = ["PrismSpectral", "PrismArc", "PrismCover", "PrismTriangle", "ConwayBridge"]
B = [
    "PrismBCounts", "PrismBData", "PrismBModel", "PrismBSelection",
    "PrismBGeometry", "PrismBReplay", "PrismBObstruction", "PrismBMatching",
    "PrismBForced", "PrismBGraph", "PrismBWeight", "PrismBWeightGraph",
    "PrismBImages", "PrismBFixed44", "PrismBFixedOverlap",
    "PrismBFresh51", "PrismBProjectionPairs",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--with-b", action="store_true", help="also check the coloring B modules")
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    extension = ".exe" if os.name == "nt" else ""
    lean = prefix / "bin" / ("lean" + extension)
    checker = prefix / "bin" / ("leanchecker" + extension)
    subprocess.run([lean, "--version"], check=True)

    # Lake can supply relative library paths. Resolve them before changing the working directory.
    libraries = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="conway-prism-") as temporary:
        build = Path(temporary)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(build), *libraries])}
        for name in SEVEN + (B if args.with_b else []):
            print("Checking", name, flush=True)
            subprocess.run([lean, "-j1", "-DElab.async=false", "-o", build / (name + ".olean"),
                            name + ".lean"], env=env, cwd=source, check=True)
            subprocess.run([checker, "--verbose", name], env=env, cwd=source, check=True)

        imports = ["ConwayBridge"]
        theorems = ["original_far_hits_every_seven", "eleven_column_lower_bound",
                    "eleven_column_minimum_attained"]
        if args.with_b:
            imports.extend(["PrismBMatching", "PrismBForced", "PrismBImages", "PrismBFixedOverlap",
                            "PrismBFresh51", "PrismBProjectionPairs"])
            theorems.extend(["BCover.no_invariant_matching", "BCover.forced_projection_contradiction",
                             "BCover.original_far_pair_quota", "BCover.Weight.twenty_four_excluded",
                             "BCover.Weight.twenty_four_distinct", "BCover.Fixed44.no_forty_fifth",
                             "BCover.Fixed44.fixed_packing_excluded", "BCover.Fixed44.at_most_twenty_eight",
                             "BCover.Fresh51.overlap_bound", "BCover.ProjectionPairs.incompatible",
                             "BCover.ProjectionPairs.example_conflict", "BCover.ProjectionPairs.example_partial"])
        audit = build / "Audit.lean"
        audit.write_text("\n".join(["import " + m for m in imports]
                                  + ["/-! Print the assumptions of the results in the note. -/"]
                                  + ["#print axioms ConwayPrism." + t for t in theorems]) + "\n",
                         encoding="utf-8")
        subprocess.run([lean, audit.name], env=env, cwd=build, check=True)


if __name__ == "__main__":
    main()
