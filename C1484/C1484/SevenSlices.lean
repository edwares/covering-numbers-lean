module

public import C1484.SevenViable

/-! A long disjunction can be certified by several independent kernel checks. -/
@[expose] public section
namespace C1484.Seven.Packed

theorem someBit_cut {α : Type} {l : List α} {f : α → ℕ} (k : ℕ)
    (h : someBit (l.take k) f = 0) (t : someBit (l.drop k) f = 0) :
    someBit l f = 0 := by
  unfold someBit at *
  conv_lhs => rw [← List.take_append_drop k l]
  rw [List.map_append,List.foldr_append,t,h]

theorem someBit_next {α : Type} {l : List α} {f : α → ℕ} (a k : ℕ)
    (h : someBit ((l.drop a).take k) f = 0) (t : someBit (l.drop (a+k)) f = 0) :
    someBit (l.drop a) f = 0 :=
  someBit_cut k h (by rw [List.drop_drop]; exact t)

theorem someBit_eq_zero_of_forall {α : Type} {l : List α} {f : α → ℕ}
    (h : ∀ x ∈ l, f x = 0) : someBit l f = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have first := h x (List.mem_cons_self ..)
    change f x ||| someBit l f = 0
    rw [first,rest]
    rfl

end C1484.Seven.Packed
