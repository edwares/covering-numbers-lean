module

public import TripleCover.Graph

@[expose] public section

/-!
# Counting demand on the two residual rows

A witness group is a list of masks known to have positive total frequency.
Masks a and b conflict when a witness group consists entirely of masks
c with a ∩ b ∩ c empty, and all three masks are distinct.

If a point with mask a has a conflicting neighbour, it must be in at
least one residual row. If its neighbours number more than m, omitting
the point from either row would force it and all these neighbours into
the other row, whose size is m + 1. Thus such a point must be in both.
This gives a purely linear obstruction to each of the surviving cliques.
-/

namespace TripleCover.Two
open Finset

def weight (n : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: L => n a + weight n L

theorem weight_eq (n : ℕ → ℕ) {L : List ℕ} (nd : L.Nodup) :
    weight n L = ∑ a ∈ L.toFinset, n a := by
  induction L with
  | nil => simp [weight]
  | cons a L ih =>
    obtain ⟨h, nd⟩ := List.nodup_cons.mp nd
    rw [weight, List.toFinset_cons, Finset.sum_insert (by simpa using h), ih nd]

variable {m : ℕ} {B : Rows m 13}

def freq (X : Finset (Pt m)) (p : Pt m → ℕ) (a : ℕ) : ℕ :=
  (X.filter fun u => p u = a).card

def select (X : Finset (Pt m)) (p : Pt m → ℕ) (q : ℕ → Bool) : Finset (Pt m) :=
  X.filter fun u => q (p u)

theorem count {X : Finset (Pt m)} {p : Pt m → ℕ} {K : List ℕ}
    (nd : K.Nodup) (hp : ∀ u ∈ X, p u ∈ K) (q : ℕ → Bool) :
    weight (freq X p) (K.filter q) = (select X p q).card := by
  rw [weight_eq _ (nd.filter q)]
  let S := select X p q
  have maps : Set.MapsTo p ↑S ↑(K.filter q).toFinset := by
    intro u hu
    obtain ⟨h, hq⟩ := mem_filter.mp hu
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp _ h,hq⟩)
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl ?_
  intro a ha
  have hq := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
  unfold freq
  congr 1
  ext u
  simp only [S, select, mem_filter]
  exact ⟨fun ⟨h,e⟩ => ⟨⟨h,e.symm ▸ hq⟩,e⟩, fun ⟨⟨h,_⟩,e⟩ => ⟨h,e⟩⟩

def conflict (M : List (List ℕ)) (a b : ℕ) : Bool :=
  a != b && M.any fun G =>
    G.all fun c => a != c && b != c && a &&& b &&& c == 0

def Equations (m : ℕ) (K : List ℕ) (n : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i < 11 → weight n (K.filter fun a => a.testBit i) +
    (if i < 2 then 3 else if i < 5 then 2 else 1) = m + 1

def Demand (m : ℕ) (K : List ℕ) (M : List (List ℕ)) (A H : List ℕ) (n : ℕ → ℕ) : Prop :=
  (∀ G ∈ M, 0 < weight n (K.filter G.contains)) ∧
  (∀ a ∈ A, 0 < weight n (K.filter (conflict M a))) ∧
  (∀ a ∈ H, m < weight n (K.filter (conflict M a))) ∧
  2*m+2 < weight n (K.filter A.contains) + weight n (K.filter H.contains)

def Certificate (K : List ℕ) : Prop :=
  K.Nodup ∧ ∃ M A H, ∀ (m : ℕ) (n : ℕ → ℕ), 6 ≤ m →
    Equations m K n → Demand m K M A H n

def Meets (T : Marks B) (p : Pt m → ℕ) : Prop :=
  ∀ u ∈ T.outside, ∀ v ∈ T.outside, ∀ w ∈ T.outside, ∀ i ∈ T.visible,
    u ∈ B i → v ∈ B i → w ∈ B i → p u &&& p v &&& p w ≠ 0

theorem conflict_pair {T : Marks B} {p : Pt m → ℕ}
    {r s : Fin 13} (hres : T.residual = {r,s}) (hB : IsCover B) (meet : Meets T p)
    {M : List (List ℕ)} (some : ∀ G ∈ M, 0 < (select T.outside p G.contains).card)
    {u v : Pt m} (hu : u ∈ T.outside) (hv : v ∈ T.outside)
    (h : conflict M (p u) (p v)) :
    u ≠ v ∧ ((u ∈ B r ∧ v ∈ B r) ∨ (u ∈ B s ∧ v ∈ B s)) := by
  obtain ⟨hne, hh⟩ := Bool.and_eq_true_iff.mp h
  have huv : u ≠ v := fun e => (bne_iff_ne.mp hne) (congrArg p e)
  obtain ⟨G, hg, hall⟩ := List.any_eq_true.mp hh
  obtain ⟨w, hw⟩ := card_pos.mp (some G hg)
  obtain ⟨hw, hwg⟩ := mem_filter.mp hw
  have he := List.all_eq_true.mp hall (p w) (List.contains_iff_mem.mp hwg)
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at he
  obtain ⟨⟨huw, hvw⟩, bad⟩ := he
  obtain ⟨i, hi, hj, hk⟩ := hB.covers u v w huv (fun e => huw (congrArg p e))
    (fun e => hvw (congrArg p e))
  have hir : i ∈ T.residual := mem_sdiff.mpr
    ⟨mem_univ _, fun hh => meet u hu v hv w hw i hh hi hj hk bad⟩
  rw [hres, mem_insert, mem_singleton] at hir
  refine ⟨huv, ?_⟩
  rcases hir with e | e
  · subst i
    exact Or.inl ⟨hi,hj⟩
  · subst i
    exact Or.inr ⟨hi,hj⟩

theorem both_rows {T : Marks B} {p : Pt m → ℕ}
    {r s : Fin 13} (hres : T.residual = {r,s}) (hB : IsCover B) (meet : Meets T p)
    {M : List (List ℕ)} (some : ∀ G ∈ M, 0 < (select T.outside p G.contains).card)
    {u : Pt m} (hu : u ∈ T.outside)
    (large : m < (select T.outside p (conflict M (p u))).card) :
    u ∈ B r := by
  by_contra h
  let S := select T.outside p (conflict M (p u))
  have pair : ∀ v ∈ S, u ≠ v ∧ u ∈ B s ∧ v ∈ B s := by
    intro v hv
    obtain ⟨hv, bad⟩ := mem_filter.mp hv
    obtain ⟨hne, hd⟩ := conflict_pair hres hB meet some hu hv bad
    exact ⟨hne, hd.resolve_left fun p => h p.1⟩
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card from Nat.zero_le m |>.trans_lt large)
  have sub : insert u S ⊆ B s :=
    insert_subset (pair v hv).2.1 (fun w hw => (pair w hw).2.2)
  have bound := card_le_card sub
  rw [card_insert_of_notMem (fun hu => (pair u hu).1 rfl), hB.size] at bound
  change m < S.card at large
  omega

theorem impossible_of {T : Marks B} (hm : 6 ≤ m) (hB : IsCover B)
    (hc : T.common.card = 2) {p : Pt m → ℕ} {K : List ℕ}
    (cert : Certificate K) (hp : ∀ u ∈ T.outside, p u ∈ K)
    (mass : ∀ i : ℕ, i < 11 → (T.outside.filter fun u => (p u).testBit i).card +
      (if i < 2 then 3 else if i < 5 then 2 else 1) = m + 1)
    (meet : Meets T p) : False := by
  obtain ⟨nd,M,A,H,valid⟩ := cert
  have heq : Equations m K (freq T.outside p) := by
    intro i hi
    rw [count nd hp]
    exact mass i hi
  obtain ⟨pos, force, heavy, total⟩ := valid m _ hm heq
  have some : ∀ G ∈ M, 0 < (select T.outside p G.contains).card := by
    intro G hG
    rw [← count nd hp]
    exact pos G hG
  have hr := T.residual_card hB
  rw [hc] at hr
  obtain ⟨r, s, _, hres⟩ := card_eq_two.mp hr
  have one : select T.outside p A.contains ⊆ B r ∪ B s := by
    intro u hu
    obtain ⟨hu, ha⟩ := mem_filter.mp hu
    have hN := force _ (List.contains_iff_mem.mp ha)
    rw [count nd hp] at hN
    obtain ⟨v, hv⟩ := card_pos.mp hN
    obtain ⟨hv, bad⟩ := mem_filter.mp hv
    obtain ⟨_, hd⟩ := conflict_pair hres hB meet some hu hv bad
    exact mem_union.mpr (hd.imp And.left And.left)
  have two : select T.outside p H.contains ⊆ B r ∩ B s := by
    intro u hu
    obtain ⟨hu, ha⟩ := mem_filter.mp hu
    have hN := heavy _ (List.contains_iff_mem.mp ha)
    rw [count nd hp] at hN
    have rev : T.residual = {s,r} := by rw [hres, pair_comm]
    exact mem_inter.mpr ⟨both_rows hres hB meet some hu hN, both_rows rev hB meet some hu hN⟩
  have cap := Nat.add_le_add (card_le_card one) (card_le_card two)
  rw [card_union_add_card_inter, hB.size, hB.size] at cap
  rw [count nd hp, count nd hp] at total
  omega

end TripleCover.Two
