"""Emit TripleCover/OneSat.lean on standard output.

No imported solver or opaque certificate. Every branching choice generates
a Lean case split. Every forced bit generates an explicit logical derivation.
Lean checks all steps, including the visible obstruction for each triple.
"""
from collections import Counter
from itertools import combinations, permutations

MASKS = [206, 316, 481, 626, 665, 775]
BAD = [(p, q, r) for p, q, r in permutations(range(6), 3)
       if MASKS[p] & MASKS[q] & MASKS[r] == 0]

# Variable 1 + 6*r + i means residual row r omits a point of type i.
# In each group the disjunction order matches Lean's association of Or.
POS = [[1 + 6*r + i for i in cols for r in rows]
       for n, width in [(1, 5), (2, 4), (3, 2)]
       for rows in combinations(range(3), n)
       for cols in combinations(range(6), width)]
NEG = [[-1-p, -7-q, -13-r] for p, q, r in BAD]
CLAUSES = POS + NEG


def atom(i):
    row, col = divmod(abs(i) - 1, 6)
    return f"{'abc'[row]} {MASKS[col]}"


def unit(index, last, context):
    """Derive the last literal of a clause, or False when no literal remains."""
    literals = CLAUSES[index]
    if index >= len(POS):
        vals = ", ".join("z" if i == last else context[-i] for i in literals)
        prefix = "fun z => " if last else ""
        return f"{prefix}u{index - len(POS)} ⟨{vals}⟩"
    j = literals.index(last) if last else len(literals) - 1
    proof = f"d{index}"
    for i in literals[:j]:
        proof = f"(Or.resolve_left {proof} {context[-i]})"
    if not last:
        return f"{context[-literals[-1]]} {proof}"
    if j == len(literals) - 1:
        return proof
    tail = context[-literals[-1]]
    for i in reversed(literals[j+1:-1]):
        tail = f"(Or.elim · {context[-i]} {tail})"
    return f"Or.resolve_right {proof} {tail}"


def derive(active, context, indent="  "):
    """Prefer contradictions, then implications, then a variable in short clauses."""
    def assume(u):
        return [(i, [v for v in c if v != -u]) for i, c in active if u not in c]

    width = min(len(c) for _, c in active)
    if width == 0:
        idx = next(i for i, c in active if not c)
        return [indent + "exact " + unit(idx, None, context)]
    if width == 1:
        idx, clause = next((i, c) for i, c in active if len(c) == 1)
        u = clause[0]
        ident = ("t" if u > 0 else "f") + str(abs(u))
        typ = ("" if u > 0 else "¬ ") + atom(u)
        proof = unit(idx, u, context)
        line = indent + f"have {ident} : {typ} := {proof}"
        return [line] + derive(assume(u), context | {u: ident}, indent)

    counts = Counter(abs(u) for _, c in active if len(c) == width for u in c)
    x = counts.most_common(1)[0][0]
    lines = [indent + f"by_cases t{x} : {atom(x)}"]
    for u in (x, -x):
        sub = derive(assume(u), context | {u: f"t{x}"}, indent + "  ")
        sub[0] = indent + "· " + sub[0][len(indent)+2:]
        lines.extend(sub)
    return lines


def inequalities(n, width):
    """Spread of omissions in one, two or three residual rows."""
    rows = "abc"[:n]
    subsets = list(combinations(MASKS, width))
    print(f"def wide{n} (a : Nat → Bool) : Prop :=")
    print(" ∧\n".join("  (" + " ∨ ".join(f"a {p}" for p in s) + ")" for s in subsets))
    print()
    print(f"theorem spread{n} {{g : Nat}} (g2 : 2 ≤ g) ({' '.join(rows)} : Nat → Nat)")
    for row in rows:
        print(f"    (h{row} : 3*g ≤ total6 {row} + 3)")
    print("    (bound : ∀ i, " + " + ".join(f"{r} i" for r in rows) + " ≤ g) :")
    print(f"    wide{n} (fun i => " + " || ".join(f"present {r} i" for r in rows) + ") := by")
    for p in MASKS:
        print(f"  have b{p} := bound {p}")
    print("  unfold total6 at " + " ".join(f"h{r}" for r in rows))
    norm = "Bool.or_eq_true, " if n > 1 else ""
    print(f"  simp only [wide{n}, present, {norm}decide_eq_true_eq]")
    print("  refine ⟨" + ", ".join("?_ " for _ in subsets) + "⟩ <;> omega")
    print()


def main():
    print("""module

public import TripleCover.Basic

@[expose] public section

/-! All relevant omission inequalities reduce to a Boolean problem
on 18 indicators. A row must omit at least two types, a pair at least
three and the three together at least five. A set contains at least
s types iff it meets every subset of 7 − s of the six types.
The final clauses exclude triples with no visible or residual meeting. -/

namespace TripleCover.One
set_option maxHeartbeats 3000000

def total6 (a : Nat → Nat) : Nat :=
  a 206 + a 316 + a 481 + a 626 + a 665 + a 775

def present (a : Nat → Nat) (x : Nat) : Bool := decide (0 < a x)
""")
    for n, width in [(1, 5), (2, 4), (3, 2)]:
        inequalities(n, width)
    print("""set_option linter.unusedVariables false in
set_option maxHeartbeats 5000000 in
theorem omission_contradiction (a b c : Nat → Bool)
    (ha : wide1 a) (hb : wide1 b) (hc : wide1 c)
    (hab : wide2 fun i => a i || b i)
    (hac : wide2 fun i => a i || c i)
    (hbc : wide2 fun i => b i || c i)
    (habc : wide3 fun i => a i || b i || c i)
    (avoid : ∀ i j k : Nat, i &&& j &&& k = 0 → i ≠ j → i ≠ k → j ≠ k →
      ¬ (a i ∧ b j ∧ c k)) : False := by
  unfold wide1 at ha hb hc
  unfold wide2 at hab hac hbc
  unfold wide3 at habc""")
    for id_, (p, q, r) in enumerate(BAD):
        print(f"  have u{id_} := avoid {MASKS[p]} {MASKS[q]} {MASKS[r]}" + " (by decide)"*4)
    print("  clear avoid")
    print("  simp only [Bool.or_eq_true, or_assoc] at hab hac hbc habc")
    first = 0
    for name in ["ha", "hb", "hc", "hab", "hac", "hbc", "habc"]:
        n = 6 if len(name) == 2 else 15
        args = ", ".join(f"d{i}" for i in range(first, first+n))
        print(f"  obtain ⟨{args}⟩ := {name}")
        first += n
    assert first == len(POS)
    print("\n".join(derive(list(enumerate(CLAUSES)), {})))
    print()
    print("""theorem count_contradiction {g : Nat} (g2 : 2 ≤ g) (a b c : Nat → Nat)
    (ha : 3*g ≤ total6 a + 3) (hb : 3*g ≤ total6 b + 3) (hc : 3*g ≤ total6 c + 3)
    (bound : ∀ i, a i + b i + c i ≤ g)
    (avoid : ∀ i j k : Nat, i &&& j &&& k = 0 → i ≠ j → i ≠ k → j ≠ k →
      0 < a i → 0 < b j → 0 < c k → False) : False := by
  refine omission_contradiction (present a) (present b) (present c)
    (spread1 g2 a ha (fun i => by have := bound i; omega))
    (spread1 g2 b hb (fun i => by have := bound i; omega))
    (spread1 g2 c hc (fun i => by have := bound i; omega))
    (spread2 g2 a b ha hb (fun i => by have := bound i; omega))
    (spread2 g2 a c ha hc (fun i => by have := bound i; omega))
    (spread2 g2 b c hb hc (fun i => by have := bound i; omega))
    (spread3 g2 a b c ha hb hc bound) ?_
  intro i j k hz hij hik hjk h
  simp only [present, decide_eq_true_eq] at h
  exact avoid i j k hz hij hik hjk h.1 h.2.1 h.2.2

end TripleCover.One""")


if __name__ == "__main__":
    main()
