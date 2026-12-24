module

public import C1484.SevenClasses

/-!
An independent numerical check of the class sizes by a sum over
five free coordinates. These counts play no role in the classification.
-/
@[expose] public section
namespace C1484.Seven

def form (a b c e f : Fin 7) := expand (val a) (val b) (val c) (val e) (val f)
def countBox (test : Weights → ℕ) :=
  ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, test (form a b c e f)
def allHits (z : Weights) := if mass z = 12 then 1 else 0
def m4 (z : Weights) : ℕ :=
  z.a.natAbs^4 + z.b.natAbs^4 + z.c.natAbs^4 + z.d.natAbs^4 + z.e.natAbs^4 +
  z.f.natAbs^4 + z.g.natAbs^4 + z.h.natAbs^4 + z.i.natAbs^4 + z.j.natAbs^4
def oneHit (k : Fin 7) (z : Weights) := if mass z = 12 then if m4 z = fourth k then 1 else 0 else 0

def orbitSize : Fin 7 → ℕ := ![30,180,360,240,20,30,120]

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

theorem census_total : countBox allHits = 980 := by decide +kernel

theorem census0 : countBox (oneHit 0) = 30 := by decide +kernel
theorem census1 : countBox (oneHit 1) = 180 := by decide +kernel
theorem census2 : countBox (oneHit 2) = 360 := by decide +kernel
theorem census3 : countBox (oneHit 3) = 240 := by decide +kernel
theorem census4 : countBox (oneHit 4) = 20 := by decide +kernel
theorem census5 : countBox (oneHit 5) = 30 := by decide +kernel
theorem census6 : countBox (oneHit 6) = 120 := by decide +kernel

theorem census_table (k : Fin 7) : countBox (oneHit k) = orbitSize k := by
  have cases7 : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  rcases cases7 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact census0
  · exact census1
  · exact census2
  · exact census3
  · exact census4
  · exact census5
  · exact census6

end C1484.Seven
