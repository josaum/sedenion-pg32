"""Check reference inputs, replay the finite checks and challenge Comparator."""

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
C = ROOT / "ComparatorChallenges"
EXPECTED = [
    "Real.two_sided", "Universal.rigidity", "Universal.universal",
    "Sparse.Action.universal", "Passes.optimal", "Passes.joint_scale",
    "IQ.tower", "IQ.unit_phase",
    "RightGraph.ambient",
]

ADAPTIVE = ["cube_law", "cycle_gap", "threshold", "exact_plan", "planned_iq"]

RATIO = ["bounds", "through_64", "violation", "intervals", "replication", "constant_iff", "asymptotic_iff", "strong_square", "fractional", "fano_game", "violation_budget"]

def require(condition, msg):
    if not condition:
        raise RuntimeError(msg)

def run(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True)

def main():
    require(__debug__, "Run without Python optimization")
    cfg = json.loads((C/"Tower.json").read_text())
    names = ["SedenionPG32.CD." + n for n in EXPECTED]
    require(cfg == dict(challenge_module="ComparatorChallenges.Tower",
                       solution_module="SedenionPG32.Results", theorem_names=names,
                       definition_names=[], permitted_axioms=[], enable_nanoda=False),
            "Unreviewed change in the Comparator contract")
    ref = (C/"Tower.lean").read_text()
    require(re.findall(r"^import (.+)$",ref,re.M) == ["SedenionPG32.CDRightGraph"],
            "Reference imports must stop before the solution")
    require(len(re.findall(r"^theorem ",ref,re.M))==len(names), "Unexpected reference declarations")
    extra = json.loads((C/"Adaptive.json").read_text())
    adapt = ["SedenionPG32.CD.Adaptive." + key for key in ADAPTIVE]
    require(extra == dict(challenge_module="ComparatorChallenges.Adaptive",
                          solution_module="SedenionPG32.AdaptiveResults", theorem_names=adapt,
                          definition_names=[], permitted_axioms=[], enable_nanoda=False),
            "Unreviewed change in the adaptive contract")
    frozen = (C/"Adaptive.lean").read_text()
    require(re.findall(r"^import (.+)$", frozen, re.M) == ["SedenionPG32.CDAdaptiveIQ"],
            "Adaptive reference must stop before AdaptiveResults")
    require(re.findall(r"^theorem (\w+)", frozen, re.M) == ADAPTIVE,
            "Unexpected adaptive reference declarations")
    ratio = json.loads((C/"Ratio.json").read_text())
    ratios = ["SedenionPG32.CD.Ratio." + key for key in RATIO]
    require(ratio == dict(challenge_module="ComparatorChallenges.Ratio",
                          solution_module="SedenionPG32.RatioResults", theorem_names=ratios,
                          definition_names=[], permitted_axioms=[], enable_nanoda=False),
            "Unreviewed change in the ratio contract")
    base = (C/"Ratio.lean").read_text()
    require(re.findall(r"^import (.+)$", base, re.M) == ["SedenionPG32.CDCredit"],
            "Ratio reference must stop before RatioResults")
    require(re.findall(r"^theorem (\w+)", base, re.M) == RATIO,
            "Unexpected ratio reference declarations")
    for p in ROOT.rglob("*.lean"):
        if ".lake" in p.parts:
            continue
        text = p.read_text()
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|propext|funext|sorryAx|run_tac|run_cmd|implemented_by|extern)\b|Classical\.|Quot\.sound|skipKernelTC|\bMathlib\b',text), str(p))
    require(not json.loads((ROOT/"lake-manifest.json").read_text())["packages"],"External packages")
    with tempfile.TemporaryDirectory() as t:
        d = Path(t)
        (d/"SedenionPG32").mkdir()
        shutil.copyfile(ROOT/"generate_seeds.py",d/"generate_seeds.py")
        run(sys.executable,"generate_seeds.py",cwd=d)
        hint = Path("SedenionPG32/SparseHints.lean")
        require((d/hint).read_bytes()==(ROOT/hint).read_bytes(), "Seed table changed")
        for script, basename in [("crosscheck.py","crosscheck"),("check_iq.py","iq"),
                                 ("check_adaptive.py","adaptive")]:
            actual = json.loads(run(sys.executable,script))
            require(actual==json.loads((ROOT/"evidence"/(basename+".json")).read_text()),script)
        print("Reference imports, 25 targets, masks, orbits, seeds, IQ and adaptive controls OK", flush=True)
        for file in ["lakefile.toml","lake-manifest.json","lean-toolchain"]:
            shutil.copyfile(ROOT/file,d/file)
        for p in (ROOT/"SedenionPG32").glob("*.lean"):
            shutil.copyfile(p,d/"SedenionPG32"/p.name)
        (d/"ComparatorChallenges").mkdir()
        swapped=ref.replace("TwoSided S ↔ Compatible S","Compatible S ↔ TwoSided S",1).replace(
            "⟨necessary S, sufficient S⟩","⟨sufficient S, necessary S⟩",1)
        require(swapped != ref,"Mutation did not apply")
        (d/"ComparatorChallenges"/"Reversed.lean").write_text(swapped)
        cfg.update(challenge_module="ComparatorChallenges.Reversed",theorem_names=names[:1])
        (d/"Reversed.json").write_text(json.dumps(cfg))
        test=subprocess.run(["lake","env","comparator","Reversed.json"],cwd=d,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        expect="Challenge and solution theorem statement do not match: '"+names[0]+"'"
        if test.returncode == 0 or expect not in test.stdout:
            print(test.stdout)
            raise RuntimeError("The negative control must fail specifically on the reversed equivalence")
        print("Negative control OK. Comparator rejected the proved converse on statement mismatch.")
        reversed_threshold = frozen.replace("Tight k ↔ k ≤ 1 := cutoff k",
                                            "k ≤ 1 ↔ Tight k := (cutoff k).symm", 1)
        require(reversed_threshold != frozen, "The threshold mutation did not apply")
        (d/"ComparatorChallenges"/"Swapped.lean").write_text(reversed_threshold)
        extra.update(challenge_module="ComparatorChallenges.Swapped", theorem_names=[adapt[2]])
        (d/"Swapped.json").write_text(json.dumps(extra))
        test = subprocess.run(["lake", "env", "comparator", "Swapped.json"], cwd=d,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        expect = "Challenge and solution theorem statement do not match: '" + adapt[2] + "'"
        if test.returncode == 0 or expect not in test.stdout:
            print(test.stdout)
            raise RuntimeError("The negative control must fail specifically on the swapped threshold")
        print("Adaptive negative control OK. Comparator rejected the proved threshold converse.")
        flipped = base.replace("Sublinear a b ↔ Line a b := removeError",
                               "Line a b ↔ Sublinear a b := removeError.symm", 1)
        require(flipped != base, "The amplification mutation did not apply")
        (d/"ComparatorChallenges"/"Asymptotic.lean").write_text(flipped)
        target = ratios[RATIO.index("asymptotic_iff")]
        ratio.update(challenge_module="ComparatorChallenges.Asymptotic", theorem_names=[target])
        (d/"Asymptotic.json").write_text(json.dumps(ratio))
        test = subprocess.run(["lake", "env", "comparator", "Asymptotic.json"], cwd=d,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        expect = "Challenge and solution theorem statement do not match: '" + target + "'"
        if test.returncode == 0 or expect not in test.stdout:
            print(test.stdout)
            raise RuntimeError("The reversed sublinear criterion must fail on statement mismatch")
        print("Ratio negative control OK. Comparator rejected the reversed sublinear criterion.")
if __name__=="__main__":
    main()
