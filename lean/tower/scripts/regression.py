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

SLIM = ["row_criterion", "row_density", "tailored_bound", "critical_shape", "row_ratio", "row_stability", "row_excess", "equality_iff", "attained", "spanning_iff"]

WIRE = ["minimal_exception", "hereditary_test", "tensor_blocks", "sign_obstruction", "indistinguishable"]

PROBE = ["local_test", "sign_pair"]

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
    slim = json.loads((C/"Slim.json").read_text())
    rows = ["SedenionPG32.CD.Ratio." + key for key in SLIM]
    require(slim == dict(challenge_module="ComparatorChallenges.Slim",
                         solution_module="SedenionPG32.SlimResults", theorem_names=rows,
                         definition_names=[], permitted_axioms=[], enable_nanoda=False),
            "Unreviewed change in the two-label contract")
    thin = (C/"Slim.lean").read_text()
    require(re.findall(r"^import (.+)$", thin, re.M) == ["SedenionPG32.CDRigiditySeven"],
            "Two-label reference must stop before SlimResults")
    require(re.findall(r"^theorem (\w+)", thin, re.M) == SLIM,
            "Unexpected two-label reference declarations")
    wire = json.loads((C/"Wire.json").read_text())
    wires = ["SedenionPG32.CD.Ratio." + key for key in WIRE]
    require(wire == dict(challenge_module="ComparatorChallenges.Wire",
                         solution_module="SedenionPG32.WireResults", theorem_names=wires,
                         definition_names=[], permitted_axioms=[], enable_nanoda=False),
            "Unreviewed change in the wire contract")
    geometry = (C/"Wire.lean").read_text()
    require(re.findall(r"^import (.+)$", geometry, re.M) == ["SedenionPG32.CDSameCuts"],
            "Wire reference must stop before WireResults")
    require(re.findall(r"^theorem (\w+)", geometry, re.M) == WIRE,
            "Unexpected wire reference declarations")
    probe = json.loads((C/"Probe.json").read_text())
    probes = ["SedenionPG32.CD.Ratio." + key for key in PROBE]
    require(probe == dict(challenge_module="ComparatorChallenges.Probe",
                          solution_module="SedenionPG32.ProbeResults", theorem_names=probes,
                          definition_names=[], permitted_axioms=[], enable_nanoda=False),
            "Unreviewed change in the sign probe contract")
    test_ref = (C/"Probe.lean").read_text()
    require(re.findall(r"^import (.+)$", test_ref, re.M) == ["SedenionPG32.CDSignProbe"],
            "Probe reference must stop before ProbeResults")
    require(re.findall(r"^theorem (\w+)", test_ref, re.M) == PROBE,
            "Unexpected probe reference declarations")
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
                                 ("check_adaptive.py","adaptive"),("check_slim.py","slim"),
                                 ("check_wire.py","wire"),("check_probe.py","probe")]:
            actual = json.loads(run(sys.executable,script))
            require(actual==json.loads((ROOT/"evidence"/(basename+".json")).read_text()),script)
        print("Reference imports, 42 targets, masks, orbits, seeds, IQ and adaptive controls OK", flush=True)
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
        swapped = thin.replace("3*n = 4*m ↔ ∃ r, Spanning S r",
                               "(∃ r, Spanning S r) ↔ 3*n = 4*m", 1)
        swapped = swapped.replace("spanningIff h t a", "(spanningIff h t a).symm", 1)
        require(swapped != thin, "The equality mutation did not apply")
        (d/"ComparatorChallenges"/"Reverse.lean").write_text(swapped)
        target = rows[SLIM.index("spanning_iff")]
        slim.update(challenge_module="ComparatorChallenges.Reverse", theorem_names=[target])
        (d/"Reverse.json").write_text(json.dumps(slim))
        test = subprocess.run(["lake", "env", "comparator", "Reverse.json"], cwd=d,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        expect = "Challenge and solution theorem statement do not match: '" + target + "'"
        if test.returncode == 0 or expect not in test.stdout:
            print(test.stdout)
            raise RuntimeError("The reversed equality must fail on statement mismatch")
        print("Slim negative control OK. Comparator rejected the reversed equality criterion.")
        reverse = geometry.replace("MinimalBad S ↔ Spanning S 1",
                                   "Spanning S 1 ↔ MinimalBad S", 1)
        reverse = reverse.replace("badIff h", "(badIff h).symm", 1)
        require(reverse != geometry, "The exception mutation did not apply")
        (d/"ComparatorChallenges"/"ReverseBad.lean").write_text(reverse)
        target = wires[WIRE.index("minimal_exception")]
        wire.update(challenge_module="ComparatorChallenges.ReverseBad", theorem_names=[target])
        (d/"ReverseBad.json").write_text(json.dumps(wire))
        test = subprocess.run(["lake", "env", "comparator", "ReverseBad.json"], cwd=d,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        expect = "Challenge and solution theorem statement do not match: '" + target + "'"
        if test.returncode == 0 or expect not in test.stdout:
            print(test.stdout)
            raise RuntimeError("The reversed exception must fail on statement mismatch")
        print("Wire negative control OK. Comparator rejected the reversed minimal exception.")
        sign = test_ref.replace("Real.TwoSided P ↔ Silent P f", "Silent P f ↔ Real.TwoSided P", 1)
        sign = sign.replace("silentIff P f", "(silentIff P f).symm", 1)
        require(sign != test_ref, "The sign test mutation did not apply")
        (d/"ComparatorChallenges"/"FlipProbe.lean").write_text(sign)
        target = probes[PROBE.index("local_test")]
        probe.update(challenge_module="ComparatorChallenges.FlipProbe", theorem_names=[target])
        (d/"FlipProbe.json").write_text(json.dumps(probe))
        test = subprocess.run(["lake", "env", "comparator", "FlipProbe.json"], cwd=d,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        expect = "Challenge and solution theorem statement do not match: '" + target + "'"
        if test.returncode == 0 or expect not in test.stdout:
            print(test.stdout)
            raise RuntimeError("The reversed sign test must fail on statement mismatch")
        print("Probe negative control OK. Comparator rejected the reversed sign test.")
if __name__=="__main__":
    main()
