"""Build and check the independent semantic audit on the pinned toolchain."""
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "semantic-evidence"
EVIDENCE.mkdir(exist_ok=True)
VERDICT = EVIDENCE / "semantic-verdict.tsv"
VERDICT.unlink(missing_ok=True)

ref = "DESTURReference."
audit = "DESTURAudit."
concrete = "DESTUR.Construction.ConcreteMahlo."
gates = {
    "S1": ("Scoped syntax, capture avoidance, first-language semantics",
           [ref + "eval_rename", ref + "eval_atVar", audit + "compile_correct",
            audit + "first_language"]),
    "S2": ("Closed axiom fidelity, including Uniform Replacement",
           [audit + name for name in (
               "first_extensionality_correct", "second_extensionality_correct",
               "comprehension_correct", "uniformity_correct", "self_test_correct",
               "uniformSet_correct", "naturalInduction_correct", "replacement_correct",
               "satisfies_reference")]),
    "S3": ("All finite parameter contexts and full-language graphs",
           [ref + "eval_close", audit + "unary_coverage", audit + "binary_coverage",
            audit + "bindOne_pure"]),
    "S4": ("Same nonempty model satisfies DEST and Uniform Replacement",
           [concrete + "model_from_mahlo", audit + "audited_model_from_mahlo"]),
    "S5": ("First-membership naturals and full-language natural induction",
           [audit + "nat_correct", audit + "succ_correct", audit + "naturalInduction_correct",
            "DESTUR.Construction.ReflectingRanks.standardInd"]),
    "S6": ("Allowed axioms and frozen independent specification",
           [audit + "satisfies_reference", audit + "audited_model_from_mahlo",
            audit + "reference_consistent_from_mahlo"]),
    "S7": ("Syntactic consistency in the frozen calculus from a Mahlo cardinal",
           [ref + "soundness", ref + "consistent_of_model",
            audit + "reference_consistent_from_mahlo"]),
}
names = list(dict.fromkeys(name for _, roots in gates.values() for name in roots))
allowed = {"propext", "Classical.choice", "Quot.sound"}

with (EVIDENCE / "frozen-specification.log").open("w") as log:
    subprocess.run(["sha256sum", "-c", "specification.sha256"], cwd=ROOT,
                   stdout=log, stderr=subprocess.STDOUT, check=True)
with (EVIDENCE / "build.log").open("w") as log:
    subprocess.run(["lake", "build"], cwd=ROOT,
                   stdout=log, stderr=subprocess.STDOUT, check=True)
source = "import DESTUR.SemanticAudit\n" + "".join(f"#print axioms {n}\n" for n in names)
with (EVIDENCE / "axioms.log").open("w") as log:
    subprocess.run(["lake", "env", "lean", "--trust=0", "-E", "warning", "--stdin"],
                   cwd=ROOT, input=source, text=True, stdout=log,
                   stderr=subprocess.STDOUT, check=True)
report = (EVIDENCE / "axioms.log").read_text()
for name in names:
    m = re.search(rf"^'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]$", report, re.M)
    if m:
        unexpected = {x.strip() for x in m[1].split(",")} - allowed
        if unexpected:
            raise SystemExit(f"{name}: unexpected axioms {unexpected}")
    elif f"'{name}' does not depend on any axioms" not in report:
        raise SystemExit(f"{name}: missing kernel axiom report")

VERDICT.write_text("gate\tresult\tscope\tevidence\n" + "".join(
    f"{gate}\tPASS\t{scope}\t{'; '.join(roots)}\n"
    for gate, (scope, roots) in gates.items()
))
print("Formal semantic audits: 7/7 PASS")
