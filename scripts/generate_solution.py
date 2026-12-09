"""Write Solution.lean and comparator.json from Challenge.lean.

Solution.lean keeps every definition and every theorem statement of
Challenge.lean character for character. It replaces each `sorry` by a
reference to the theorem of the same name proved in the library
`StochasticCorrector` (namespace `StochasticCorrectorProofs`).

    python scripts/generate_solution.py
"""
from __future__ import annotations
import json
import re
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]
NS = "OriginOfLife.StochasticCorrector"
OPEN, CLOSE = "([{", ")]}"
TRANSFER = """\
  have hK : ∀ {g : ℕ} (rate : Comp g → Species g → ℝ) (r : ℝ) (k : ℕ) (x y : Comp g),
      stepKernel rate r k x y = StochasticCorrectorProofs.stepKernel rate r k x y := by
    intro g rate r k
    induction k with
    | zero => intro x y; simp [stepKernel, StochasticCorrectorProofs.stepKernel]
    | succ k ih =>
      intro x y
      simp only [stepKernel, StochasticCorrectorProofs.stepKernel, ih]
      rfl
  have hR : ∀ {g : ℕ} (rate : Comp g → Species g → ℝ) (N : ℕ) (r : ℝ),
      renewal rate N r = StochasticCorrectorProofs.renewal rate N r := by
    intro g rate N r
    unfold renewal StochasticCorrectorProofs.renewal cycleKernel
      StochasticCorrectorProofs.cycleKernel
    simp only [hK]
    rfl
  simp only [hR]
"""


def binder_names(signature: str) -> list[str]:
    """Names bound by explicit and implicit binders before the top-level colon."""
    names, depth, start, kind, i = [], 0, None, None, 0
    while i < len(signature):
        ch = signature[i]
        if ch in OPEN:
            if depth == 0:
                start, kind = i, ch
            depth += 1
        elif ch in CLOSE:
            depth -= 1
            if depth == 0 and kind in "({":
                group = signature[start + 1:i]
                head = group.split(":", 1)[0]
                names += head.split()
        elif ch == ":" and depth == 0:
            break
        i += 1
    return names


def main() -> None:
    src = (PKG / "Challenge.lean").read_text(encoding="utf-8")
    pattern = re.compile(r"^(theorem\s+(\w+)(.*?):= by\n)  sorry\n", re.S | re.M)
    names: list[str] = []

    def fill(m: re.Match) -> str:
        head, name, signature = m.group(1), m.group(2), m.group(3)
        names.append(name)
        args = "".join(f" ({n} := {n})" for n in binder_names(signature))
        # `stepKernel` is defined by structural recursion, and two copies of such a definition
        # are not definitionally comparable. Statements that mention the renewal operator first
        # transfer it to the library's copy, by induction on the number of reactions.
        transfer = TRANSFER if "renewal" in signature else ""
        return head + transfer + f"  exact StochasticCorrectorProofs.{name}{args}\n"

    out, count = pattern.subn(fill, src)
    header_end = out.index("/-!")
    imports = out[:header_end].rstrip("\n") + "\n\npublic import StochasticCorrector\n\n"
    body = out[header_end:]
    for old, new in [
        ("This file is the statement-only specification that accompanies the paper",
         "This file is the solution file that accompanies the paper"),
        ("It contains definitions and theorem statements and no proofs:\n"
         "every theorem body is `sorry` here and is proved, with the identical\n"
         "statement, in `Solution.lean`.",
         "Its definitions and statements are those of\n"
         "`Challenge.lean`, character for character, and every theorem is proved.\n"
         "The proofs live in the library `StochasticCorrector`.")]:
        assert body.count(old) == 1, old
        body = body.replace(old, new)
    assert "sorry" not in body.replace("`sorry`", ""), "a sorry survived"
    (PKG / "Solution.lean").write_text(imports + body, encoding="utf-8", newline="\n")
    comparator = {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": [f"{NS}.{n}" for n in names],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }
    (PKG / "comparator.json").write_text(json.dumps(comparator, indent=2) + "\n",
                                         encoding="utf-8", newline="\n")
    print(f"Solution.lean and comparator.json written: {count} theorems")


if __name__ == "__main__":
    main()
