module
public import C1484.SevenViable

/-! Counts up to 63 in each lane and comparison with a natural threshold. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

def amount (b : ℕ) (s : Acc) := value b s.1 + 32 * bit b s.2

private theorem add_small (b x : ℕ) (s : Acc)
    (lt : bit b x + amount b s < 64) :
    amount b (push6 x s) = bit b x + amount b s := by
  let t := s.1
  have h1 := bit_add b x t.a
  have h2 := bit_add b (x &&& t.a) t.b
  have h3 := bit_add b (x &&& t.a &&& t.b) t.c
  have h4 := bit_add b (x &&& t.a &&& t.b &&& t.c) t.d
  have h5 := bit_add b (x &&& t.a &&& t.b &&& t.c &&& t.d) t.e
  have h6 := bit_add b (x &&& t.a &&& t.b &&& t.c &&& t.d &&& t.e) s.2
  simp only [amount, push6, value, push] at lt ⊢
  dsimp only [t] at h1 h2 h3 h4 h5 h6
  omega

theorem acc_eq (b : ℕ) (l : List ℕ) (lt : (l.map (bit b)).sum < 64) :
    amount b (acc l) = (l.map (bit b)).sum := by
  induction l with
  | nil => simp [amount,acc,value,zero,bit]
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons] at lt ⊢
    have small := ih (by omega)
    rw [← small]
    change amount b (push6 x (acc l)) = _
    exact add_small b x _ (by rwa [small])

private theorem more_spec {b p y r : ℕ} (n x : ℕ)
    (bound : r < p) (known : y.testBit b = true ↔ n % p < r) :
    (more n p x y).testBit b = true ↔ n % (p+p) < r + p * bit b x := by
  have dv := Nat.mod_mod_of_dvd n (Nat.dvd_add (dvd_refl p) (dvd_refl p))
  unfold more
  split
  next lt =>
    rw [Nat.mod_eq_of_lt lt] at dv
    rw [Nat.testBit_or,Bool.or_eq_true,known]
    unfold bit
    cases x.testBit b <;> simp <;> omega
  next ge =>
    have lt := Nat.mod_lt n (show 0 < p+p by omega)
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt ge), Nat.mod_eq_of_lt (show n % (p+p) - p < p by omega)] at dv
    rw [Nat.testBit_and,Bool.and_eq_true,known]
    unfold bit
    cases x.testBit b <;> simp <;> omega

theorem over_spec (b n : ℕ) (s : Acc) :
    (over n s).testBit b = true ↔ n < amount b s := by
  obtain ⟨⟨a,c,d,e,f⟩,g⟩ := s
  have ba := bound_bit b a
  have bc := bound_bit b c
  have bd := bound_bit b d
  have be := bound_bit b e
  have bf := bound_bit b f
  have bg := bound_bit b g
  simp only [over,amount,value]
  split
  · simp; omega
  next small =>
    have z : (0 : ℕ).testBit b = true ↔ n%1 < 0 := by simp
    have h1 := more_spec n a (p:=1) (by omega) z
    have h2 := more_spec n c (p:=2) (by omega) h1
    have h3 := more_spec n d (p:=4) (by omega) h2
    have h4 := more_spec n e (p:=8) (by omega) h3
    have h5 := more_spec n f (p:=16) (by omega) h4
    have h6 := more_spec n g (p:=32) (by omega) h5
    rw [h6, Nat.mod_eq_of_lt (show n < 32+32 by omega)]
    simp

theorem ones_at {b N : ℕ} (lt : b < N) : (ones N).testBit b = true := by
  simp [ones,Nat.testBit_two_pow_sub_one,lt]

theorem le_on {b N n : ℕ} {s : Acc} (lt : b < N) (le : amount b s ≤ n) :
    (atMost N n s).testBit b = true := by
  have off := Bool.eq_false_iff.mpr (mt (over_spec b n s).mp (not_lt.mpr le))
  simp [atMost,Nat.testBit_xor,ones_at lt,off]

theorem ge_on {b N n : ℕ} {s : Acc} (lt : b < N) (le : n ≤ amount b s) :
    (atLeast N n s).testBit b = true := by
  unfold atLeast
  split
  · exact ones_at lt
  · exact (over_spec b _ s).mpr (by omega)

theorem test_on {α : Type} {N j : ℕ} {l : List α} {f : α → ℕ}
    (lt : j < N) (h : ∀ x ∈ l, (f x).testBit j = true) :
    (testAll N l f).testBit j = true := by
  apply and_at.mpr
  refine ⟨?_,ones_at lt⟩
  intro u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  exact h x hx

theorem some_on {α : Type} {j : ℕ} {l : List α} {f : α → ℕ}
    (x : α) (hx : x ∈ l) (h : (f x).testBit j = true) :
    (someBit l f).testBit j = true := by
  exact or_at.mpr ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,h⟩

@[simp] theorem member_iff {n : ℕ} {p : Finset (Fin n)} {i : Fin n} :
    i ∈ members p ↔ i ∈ p := by simp [members,List.mem_finRange]

theorem member_sum {n : ℕ} (p : Finset (Fin n)) (f : Fin n → ℕ) :
    ((members p).map f).sum = ∑ i ∈ p, f i := by
  have no : (members p).Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have eq : (members p).toFinset = p := by ext; simp
  rw [← List.sum_toFinset f no,eq]

theorem card_acc {n j : ℕ} {p : Finset (Fin n)} {f : Fin n → ℕ}
    (lim : n < 64) :
    amount j (acc ((members p).map f)) = (p.filter fun i => (f i).testBit j).card := by
  have eq : (((members p).map f).map (bit j)).sum =
      (p.filter fun i => (f i).testBit j).card := by
    rw [List.map_map,member_sum,card_filter]
    refine sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply,bit]
    cases (f i).testBit j <;> rfl
  rw [acc_eq,eq]
  rw [eq]
  exact (card_le_univ _).trans_lt (by simpa using lim)

end C1484.Seven.Packed
