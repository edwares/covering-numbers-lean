module

public import C1484.SevenPackedSound
public import C1484.SevenPackedChecks

/-!
# The seven numerical checks on the canonical streams

The finite statement below intentionally makes no completeness assumption.
Transport to arbitrary sides is a separate theorem about the catalog.
-/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

def data : Fin 7 → Data := ![c1,c2,c3,c4,c5,c6,c7]

theorem verified1 : Verified (rep 0) c1 := by
  apply verify_chunks (m:=5) (n:=3) rfl
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨job1_0,job1_1,job1_2,job1_3,job1_4,trivial⟩

theorem verified2 : Verified (rep 1) c2 := by
  apply verify_chunks (m:=2) (n:=26) rfl
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨job2_0,job2_1,trivial⟩

theorem verified3 : Verified (rep 2) c3 := by
  apply verify_chunks (m:=1) (n:=100) rfl
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨job3_0,trivial⟩

theorem verified4 : Verified (rep 3) c4 := by
  apply verify_chunks (m:=1) (n:=21) rfl
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨job4_0,trivial⟩

theorem verified5 : Verified (rep 4) c5 := by
  apply verify_chunks (m:=1) (n:=31) rfl
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨job5_0,trivial⟩

theorem verified6 : Verified (rep 5) c6 := by
  apply verify_chunks (m:=1) (n:=2) rfl
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨job6_0,trivial⟩

theorem verified7 : Verified (rep 6) c7 := by
  apply verify_chunks (m:=1) (n:=11) rfl
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨job7_0,trivial⟩

theorem verified : ∀ k, Verified (rep k) (data k) := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨verified1,verified2,verified3,verified4,verified5,verified6,verified7,trivial⟩

theorem canonicalDemand (k : Fin 7) (X Y : Side)
    (x : Objects (data k).L (data k).m X) (y : Objects (data k).D (data k).n Y) :
    27 ≤ ∑ i, demand (missed (rep k) X Y) i :=
  lookup_demand (verified k) x y

theorem canonicalBlocked (k : Fin 7) :
    ∀ X Y, Objects (data k).L (data k).m X → Objects (data k).D (data k).n Y →
    ∀ R : Rows, (∀ u, (R u).card = 8) → ¬ covers R (missed (rep k) X Y) :=
  lookup (verified k)

end C1484.Seven.Packed
