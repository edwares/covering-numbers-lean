module
public import C1484.SevenViableProof

/-! Pair-incidence budget for the branch with one column of size five. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

def highDeg (z i : Point) : ℕ := if i = z then 5 else 4

def futureMin (A : Array6) (z i k : Point) : ℕ :=
  max (highDeg z i + highDeg z k - 7) (3 - (A i ∩ A k).card)

def reserve (A : Array6) (Q : Finset Point) (z i : Point) :=
  ((List.finRange 12).map fun k => if k ∈ Q then 0 else futureMin A z i k).sum

def occupied (P : Finset Point) (C : Codes) (i : Point) :=
  (members P).flatMap fun k =>
    (List.finRange 7).map fun r => C i r &&& C k r

def oldUse (P : Finset Point) (C : Codes) (i : Point) :=
  acc (occupied P C i)

def newUse (P : Finset Point) (C : Codes) (c : Column) :=
  (members P).flatMap fun k => (members c).map (C k)

def highBudget (A : Array6) (P : Finset Point) (v z : Point)
    (C : Codes) (N : ℕ) (c : Column) : ℕ :=
  let Q := insert v P
  let old := testAll N (members P) fun i =>
    let s := ((members c).map (C i)).foldr push6 (oldUse P C i)
    atMost N (7 * highDeg z i - reserve A Q z i) s
  old &&& atMost N (6 * highDeg z v - reserve A Q z v) (acc (newUse P C c))

end C1484.Seven.Packed
