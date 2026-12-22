module
public import C1484.SevenRouting

/-! Soundness for arbitrary routing masks. No construction of the
switches needs to be trusted and no bijection of column indices is assumed. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

theorem select_bit (m x y j : ℕ) :
    (select m x y).testBit j = if m.testBit j then x.testBit j else y.testBit j := by
  simp only [select,Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit j <;> cases x.testBit j <;> cases y.testBit j <;> rfl

theorem layer_bit (s : Shift) (j : ℕ) :
    ∃ k : ℕ, ∀ w, (layer s w).testBit j = w.testBit k := by
  by_cases hi : s.2.testBit j = true
  · exact ⟨s.1+j,fun w => by simp only [layer,select_bit,ite_eq_left hi,Nat.testBit_shiftRight]⟩
  by_cases lo : (s.2 <<< s.1).testBit j = true
  · have ge : j ≥ s.1 := by
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true] at lo
      exact of_decide_eq_true lo.1
    refine ⟨j-s.1, fun w => ?_⟩
    simp only [layer,select_bit,ite_eq_right hi,ite_eq_left lo]
    simp only [Nat.testBit_shiftLeft,
      decide_eq_true ge,Bool.true_and]
  · exact ⟨j,fun w => by simp only [layer,select_bit,ite_eq_right hi,ite_eq_right lo]⟩

theorem gather_bit (p : List Shift) (j : ℕ) :
    ∃ k : ℕ, ∀ w, (gather p w).testBit j = w.testBit k := by
  induction p generalizing j with
  | nil => exact ⟨j,fun _ => rfl⟩
  | cons s t ih =>
    obtain ⟨k,hk⟩ := layer_bit s j
    obtain ⟨r,hr⟩ := ih k
    exact ⟨r,fun w => (hk _).trans (hr w)⟩

theorem table7_eq (f : Fin 7 → ℕ) : table7 f = f := by
  apply funext
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem rowLayer_bit (s : RowSwitch) (j : ℕ) :
    ∃ π : Equiv.Perm (Fin 7), ∀ f r, (rowLayer s f r).testBit j = (f (π r)).testBit j := by
  by_cases h : s.2.2.testBit j = true
  · exact ⟨Equiv.swap s.1 s.2.1,fun f r => by simp [rowLayer,table7_eq,select_bit,h]⟩
  · exact ⟨Equiv.refl _,fun f r => by simp [rowLayer,table7_eq,select_bit,h]⟩

theorem shuffle_bit (s : List RowSwitch) (j : ℕ) :
    ∃ π : Equiv.Perm (Fin 7), ∀ f r, (shuffle s f r).testBit j = (f (π r)).testBit j := by
  induction s with
  | nil => exact ⟨Equiv.refl _,fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨π,hπ⟩ := rowLayer_bit a j
    obtain ⟨τ,hτ⟩ := ih
    exact ⟨π.trans τ,fun f r => (hπ _ r).trans (hτ f _)⟩

theorem routing_sound {p : Routing} {C D : Codes} {m n : ℕ} {g : Point → Point}
    (ok : routingOK p C m D n g = true) :
    ∀ X, Objects C m X → Objects D n (X ∘ g) := by
  intro X x
  obtain ⟨j,hj,σ,hσ⟩ := x
  obtain ⟨sentinel,eq⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨k,hk⟩ := gather_bit p.1 j
  obtain ⟨π,hπ⟩ := shuffle_bit p.2 j
  have mark : (ones m).testBit j = true := by
    simp [ones,Nat.testBit_two_pow_sub_one,hj]
  have valid : k < n := by
    have e := congrArg (fun x : ℕ => x.testBit j) (beq_iff_eq.mp sentinel)
    simp only [Nat.testBit_and,hk,ones,Nat.testBit_two_pow_sub_one] at e
    simpa [hj] using e
  refine ⟨k,valid,σ.trans π,fun i => ?_⟩
  have hbits (r : Fin 7) : (D i (π r)).testBit k = (C (g i) r).testBit j := by
    have he := List.all_eq_true.mp eq i (List.mem_finRange i)
    have e := List.all_eq_true.mp he r (List.mem_finRange r)
    have eb := congrArg (fun x : ℕ => x.testBit j) (beq_iff_eq.mp e)
    simpa only [Nat.testBit_and,mark,Bool.true_and,routed,hπ,table7_eq,hk] using eb
  ext t
  obtain ⟨r,rfl⟩ := π.surjective t
  have eqr : π r ∈ read D k i ↔ r ∈ read C j (g i) := by
    simp [read,hbits]
  rw [eqr,hσ]
  rw [mem_map_equiv,mem_map_equiv]
  simp

theorem inclusion_sound {p : Routing} {B : Data} (ok : inclusionOK p B = true) :
    ∀ X, Objects B.L B.m X → Objects B.D B.n X :=
  routing_sound ok

theorem generator_sound {p : Routing} {B : Data} {g : Equiv.Perm Point}
    (ok : generatorOK p B g = true) :
    ∀ X, Objects B.D B.n X → Objects B.D B.n (X ∘ g.symm) :=
  routing_sound ok

end C1484.Seven.Packed
