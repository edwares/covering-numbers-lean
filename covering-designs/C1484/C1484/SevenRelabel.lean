module

public import C1484.SevenBalance

/-! Relabelings of both rows and points. Equality of signed weights for
two common arrays is enough to construct a bijection of their columns. -/
@[expose] public section
open Finset
namespace C1484.Seven

abbrev Ren := Equiv.Perm Index

/-- The new row r is the old row p r. -/
def move (p : Ren) (X : Array6) : Array6 := fun i => (X i).map p.symm.toEmbedding

theorem move_mem (p : Ren) (X : Array6) (i : Vertex) (r : Index) :
    r ∈ move p X i ↔ p r ∈ X i := by
  simp [move,mem_map_equiv]

theorem move_common {X : Array6} (h : Common X) (p : Ren) : Common (move p X) := by
  refine ⟨fun i => ?_, fun r => ?_, fun i j => ?_⟩
  · rw [move,card_map,h.1]
  · simp only [move_mem]
    exact h.2.1 _
  · obtain ⟨r,hi,hj⟩ := h.2.2 i j
    exact ⟨p.symm r,by simpa only [move_mem,Equiv.apply_symm_apply] using hi,
      by simpa only [move_mem,Equiv.apply_symm_apply] using hj⟩

theorem move_twice (p q : Ren) (X : Array6) :
    move q (move p X) = move (q.trans p) X := by
  funext i
  ext r
  simp only [move_mem,Equiv.trans_apply]

theorem freq_move (p : Ren) (X : Array6) (s : Support) :
    freq (move p X) s = freq X (s.map p.toEmbedding) := by
  have e (i : Vertex) : move p X i = s ↔ X i = s.map p.toEmbedding := by
    have back : (move p X i).map p.toEmbedding = X i := by
      ext r
      simp [mem_map_equiv,move_mem]
    exact (map_inj (f:=p.toEmbedding)).symm.trans (by rw [back])
  simp only [freq,e]

theorem weights_eq {X Y : Array6} (eq : weights X = weights Y) :
    ∀ k, weight X k = weight Y k := by
  simp only [weights,Weights.mk.injEq] at eq
  intro k
  have cases10 : ∀ k : Fin 10, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
      k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by decide
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := eq
  rcases cases10 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem freq_eq {X Y : Array6} (h : Common X) (g : Common Y)
    (eq : weights X = weights Y) (s : Support) : freq X s = freq Y s := by
  have same (k : Fin 10) : freq X (pos k) = freq Y (pos k) ∧
      freq X (neg k) = freq Y (neg k) := by
    have d := weights_eq eq k
    have u := exclusive h k
    have v := exclusive g k
    unfold weight at d
    omega
  by_cases sz : s.card = 3
  · have inside := mem_powersetCard.mpr ⟨subset_univ s,sz⟩
    rw [split_triples] at inside
    rcases mem_union.mp inside with hi|hi
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      exact (same k).1
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      exact (same k).2
  · have zero (Z : Array6) (hz : Common Z) : freq Z s = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro i hi
      exact sz ((mem_filter.mp hi).2 ▸ hz.1 i)
    rw [zero X h,zero Y g]

theorem match_points {X Y : Array6} (h : Common X) (g : Common Y)
    (eq : weights X = weights Y) : ∃ π : Equiv.Perm Vertex, ∀ i, X i = Y (π i) := by
  let t (s : Support) : {i // X i = s} ≃ {i // Y i = s} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype,Fintype.card_subtype]
      exact freq_eq h g eq s)
  exact ⟨Equiv.ofFiberEquiv t,fun i => (Equiv.ofFiberEquiv_map t i).symm⟩

/-- Row order and point order are both arbitrary. -/
def Iso (X Y : Array6) : Prop :=
  ∃ (p : Ren) (π : Equiv.Perm Vertex), ∀ i r, r ∈ X i ↔ p r ∈ Y (π i)

theorem iso_of_moves {X Y : Array6} (h : Common X) (g : Common Y)
    (p q : Ren) (eq : weights (move p X) = weights (move q Y)) : Iso X Y := by
  obtain ⟨π,hπ⟩ := match_points (move_common h p) (move_common g q) eq
  refine ⟨p.symm.trans q,π,?_⟩
  intro i r
  have e : p.symm r ∈ move p X i ↔ p.symm r ∈ move q Y (π i) := by rw [hπ]
  simpa only [move_mem,Equiv.apply_symm_apply,Equiv.trans_apply] using e

/-- A row- and point-invariant fourth moment of the multiplicities. -/
def moment (X : Array6) := ∑ i, freq X (X i) ^ 3

theorem moment_iso {X Y : Array6} (h : Iso X Y) : moment X = moment Y := by
  obtain ⟨p,π,h⟩ := h
  apply Fintype.sum_equiv π
  intro i
  have eq (j : Vertex) : X j = X i ↔ Y (π j) = Y (π i) := by
    constructor
    · intro e
      ext r
      obtain ⟨k,rfl⟩ := p.surjective r
      rw [← h,← h,e]
    · intro e
      ext r
      rw [h,h,e]
  have count : freq X (X i) = freq Y (Y (π i)) := by
    simp only [freq,card_eq_sum_ones,sum_filter]
    exact Fintype.sum_equiv π _ _ (fun j => by simp only [eq])
  rw [count]

def perm (v w : Index → Index) (left : ∀ i, w (v i) = i) (right : ∀ i, v (w i) = i) : Ren :=
  ⟨v,w,left,right⟩

end C1484.Seven
