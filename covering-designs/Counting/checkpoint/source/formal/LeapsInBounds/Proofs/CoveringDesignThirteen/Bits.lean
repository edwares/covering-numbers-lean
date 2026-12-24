module
public import LeapsInBounds.Proofs.CoveringDesignStars

/-!
# Equal intersections of six-subsets of twelve rows

The bit at position j of mask n x d tests whether the first n bits of j
and x have d common ones. Splitting all subsets at the last row computes
the whole mask with shifts and unions. A clique search then branches on
the largest remaining index, either omitting it or keeping its neighbors.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignThirteen
open Finset

abbrev R := Fin 12
abbrev Pattern := Finset R
abbrev On (m i : ℕ) := m.testBit i = true

def mask : Nat → Nat → Nat → Nat
 | 0, _, d => if d = 0 then 1 else 0
 | n+1,x,d =>
   let a := mask n x d
   let b := if x.testBit n then if d = 0 then 0 else mask n x (d-1) else a
   a ||| (b <<< 2^n)
def allowed (u v : Nat) := mask 12 4095 6 &&& mask 12 u 3 &&& mask 12 v 3
def high : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m =>
    let v := m >>> (2^n)
    if v == 0 then high n m else 2^n + high n v

def search : Nat → Nat → Nat → Bool
 | 0,_,_ => false
 | fuel+1, n, m =>
    if n == 0 then false else
    if m == 0 then true else
    let i := (high 12 m)
    let r := m ^^^ 2^i
    search fuel n r && search fuel (n-1) (r &&& mask 12 i 3)


def bits (a : Pattern) := a.image Fin.val
def enc (a : Pattern) : ℕ → ℕ
  | 0 => 0
  | n+1 => if n ∈ bits a then 2^n + enc a n else enc a n

def word (a : Pattern) := enc a 12
def readSet (x : ℕ) : Pattern := univ.filter fun i => x.testBit i.val

theorem small (a : Pattern) (n : ℕ) : enc a n < 2^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih => rw [enc,pow_succ]; split <;> omega

theorem flag (a : Pattern) {i n : ℕ} (lt : i < n) :
    On (enc a n) i ↔ i ∈ bits a := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold On
    rw [enc]
    by_cases eq : i = n
    · subst i
      split <;> simp_all only [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (small a n),Bool.not_false,Bool.false_eq_true,iff_true,iff_self]
    · have hi : i < n := by omega
      split <;> simpa only [Nat.testBit_two_pow_add_gt hi] using ih hi

theorem read_word (a : Pattern) : readSet (word a) = a := by
  ext i
  rw [readSet,mem_filter]
  change (_ ∧ On (enc a 12) i.val) ↔ _
  rw [flag a i.isLt]
  simp [bits,Fin.val_inj]

theorem mark (x : ℕ) (a : Pattern) (n : ℕ) :
    On (mask n x (((range n ∩ bits a).filter fun i => x.testBit i).card)) (enc a n) := by
  induction n with
  | zero => simp [mask,enc,On]
  | succ n ih =>
    rw [mask,enc]
    simp only [On,Nat.testBit_or,Bool.or_eq_true]
    by_cases hn : n ∈ bits a
    · right
      rw [ite_eq_left hn,Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.le_add_right,true_and,Nat.add_sub_cancel_left]
      rw [range_add_one,insert_inter_of_mem hn]
      have ne : n ∉ ((range n ∩ bits a).filter fun i => x.testBit i) := by simp
      rw [filter_insert]
      by_cases hx : x.testBit n = true
      · simp only [hx,ite_true,card_insert_of_notMem ne,Nat.add_one_ne_zero,ite_false,
          Nat.add_sub_cancel]
        exact ih
      · rw [ite_eq_right hx,ite_eq_right hx]; exact ih
    · left
      rw [ite_eq_right hn,range_add_one,insert_inter_of_notMem hn]
      exact ih

theorem inMask (x : ℕ) (a : Pattern) :
    On (mask 12 x (a ∩ readSet x).card) (word a) := by
  have eq : (range 12 ∩ bits a).filter (fun i => x.testBit i) =
      (a ∩ readSet x).image Fin.val := by
    ext i
    simp only [mem_filter,mem_inter,mem_range,bits,mem_image,readSet,mem_univ,true_and]
    constructor
    · rintro ⟨⟨_,j,hj,rfl⟩,hx⟩
      exact ⟨j,⟨hj,hx⟩,rfl⟩
    · rintro ⟨j,⟨hj,hx⟩,rfl⟩
      exact ⟨⟨j.isLt,j,hj,rfl⟩,hx⟩
  have := mark x a 12
  rwa [eq,card_image_of_injective _ Fin.val_injective] at this

theorem excludes (fuel n m : ℕ) (ok : search fuel n m = true) (S : Finset Pattern)
    (clique : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → (b ∩ a).card = 3)
    (sub : ∀ a ∈ S, On m (word a)) : S.card < n := by
  induction fuel generalizing n m S with
  | zero => simp [search] at ok
  | succ fuel ih =>
    by_cases zn : n = 0
    · simp [search,zn] at ok
    by_cases zm : m = 0
    · have : S = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => by
        have := sub a ha; simp [zm,On] at this
      rw [this,card_empty]; omega
    rw [search,ite_eq_right (by simpa using zn),ite_eq_right (by simpa using zm)] at ok
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
    have keep (a) (ha : a ∈ S) (ne : (high 12 m) ≠ word a) : On (m ^^^ 2^(high 12 m)) (word a) := by
      rw [On,Nat.testBit_xor,Nat.testBit_two_pow_of_ne ne]
      simpa using sub a ha
    by_cases h : ∃ a ∈ S, (high 12 m) = word a
    · obtain ⟨a,ha,eq⟩ := h
      have smaller := ih _ _ r (S.erase a)
        (fun b hb c hc => clique b (mem_erase.mp hb).2 c (mem_erase.mp hc).2) (by
          intro b hb
          obtain ⟨ne,hb⟩ := mem_erase.mp hb
          rw [On,Nat.testBit_and,Bool.and_eq_true]
          refine ⟨keep b hb (by
            intro e; apply ne; rw [← read_word b,← read_word a,← eq,← e]),?_⟩
          have hit := inMask (word a) b
          rwa [read_word,clique a ha b hb ne,← eq] at hit)
      rw [card_erase_of_mem ha] at smaller
      omega
    · exact ih _ _ l S clique fun a ha => keep a ha (fun e => h ⟨a,ha,e⟩)

end LeapsInBounds.Proofs.CoveringDesignThirteen
