module
public import C1484.SevenViable

/-!
# A bit-parallel certificate of transitions between search layers

Each board stores one partial assignment per occupied bit position.
A successful offset witness at position j certifies an extension at
j + add - sub. The check needs no uniqueness, no ordering of the
board, and no trust in the choice of offsets.
-/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

structure Board where
  C : Codes
  n : ℕ
  active : ℕ

def Board.live (B : Board) := B.active &&& ones B.n

structure Offset where
  add : ℕ
  sub : ℕ

def Offset.look (s : Offset) (x : ℕ) : ℕ := (x <<< s.sub) >>> s.add

theorem Offset.look_at (s : Offset) (x j : ℕ) :
    (s.look x).testBit j =
      (decide (s.sub ≤ s.add+j) && x.testBit (s.add+j-s.sub)) := by
  rw [Offset.look,Nat.testBit_shiftRight,Nat.testBit_shiftLeft]

def different (P : Finset Point) (B T : Board) (s : Offset) : ℕ :=
  someBit (members P) fun i =>
    someBit (List.finRange 7) fun r => B.C i r ^^^ s.look (T.C i r)

def prefixMask (P : Finset Point) (B T : Board) (s : Offset) : ℕ :=
  s.look T.live &&& (ones B.n ^^^ different P B T s)

def columnMask (T : Board) (v : Point) (c : Column) : ℕ :=
  testAll T.n (List.finRange 7) fun r =>
    if r ∈ c then T.C v r else ones T.n ^^^ T.C v r

def routedMask (P : Finset Point) (v : Point) (B T : Board) (S : List Offset) (c : Column) : ℕ :=
  someBit S fun s => prefixMask P B T s &&& s.look (columnMask T v c)

def laneCheck (A : Array6) (P : Finset Point) (v : Point) (D : Finset Point)
    (B T : Board) (S : List Offset) (c : Column) : ℕ :=
  let use := B.live &&& viable A P v D B.C B.n c
  use &&& (ones B.n ^^^ routedMask P v B T S c)

def boardCheck (A : Array6) (P : Finset Point) (v : Point) (D : Finset Point)
    (B T : Board) (S : List Offset) : ℕ :=
  someBit (choices D v) (laneCheck A P v D B T S)

theorem live_lt {B : Board} {j : ℕ} (h : B.live.testBit j = true) : j < B.n := by
  simp only [Board.live,ones,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2

theorem column_at {T : Board} {v : Point} {c : Column} {j : ℕ}
    (on : (columnMask T v c).testBit j = true) : read T.C j v = c := by
  unfold columnMask testAll at on
  obtain ⟨rows,lt⟩ := and_at.mp on
  ext r
  simp only [read,mem_filter,mem_univ,true_and]
  have e := rows _ (List.mem_map.mpr ⟨r,List.mem_finRange _,rfl⟩)
  by_cases hr : r ∈ c
  · simp [hr] at e
    simp [hr,e]
  · simp only [ite_eq_right hr,Nat.testBit_xor,lt] at e
    cases b : (T.C v r).testBit j <;> simp [b,hr] at e ⊢

theorem prefix_at {P : Finset Point} {B T : Board} {s : Offset} {j : ℕ}
    (lt : j < B.n) (on : (prefixMask P B T s).testBit j = true) :
    T.live.testBit (s.add+j-s.sub) = true ∧
      Agrees P (read B.C j) (read T.C (s.add+j-s.sub)) := by
  simp only [prefixMask,Nat.testBit_and,Bool.and_eq_true,Offset.look_at,
    Nat.testBit_xor,ones,Nat.testBit_two_pow_sub_one,decide_eq_true lt] at on
  obtain ⟨⟨le,target⟩,off⟩ := on
  refine ⟨target,?_⟩
  intro i hi
  ext r
  have mem : i ∈ members P := by simp [members,hi]
  have none : (B.C i r ^^^ s.look (T.C i r)).testBit j ≠ true := by
    intro h
    have bad : (different P B T s).testBit j = true := by
      unfold different someBit
      exact or_at.mpr ⟨_,List.mem_map.mpr ⟨i,mem,rfl⟩,
        or_at.mpr ⟨_,List.mem_map.mpr ⟨r,List.mem_finRange _,rfl⟩,h⟩⟩
    simp [bad] at off
  rw [Nat.testBit_xor,Offset.look_at,le,Bool.true_and] at none
  simp only [read,mem_filter,mem_univ,true_and]
  cases e : (B.C i r).testBit j <;> cases f : (T.C i r).testBit (s.add+j-s.sub) <;>
    simp [e,f] at none ⊢

theorem routedMask_at {P : Finset Point} {v : Point} {B T : Board} {S : List Offset}
    {c : Column} {j : ℕ} (lt : j < B.n) (on : (routedMask P v B T S c).testBit j = true) :
    ∃ u, T.live.testBit u = true ∧ Agrees P (read B.C j) (read T.C u) ∧ read T.C u v = c := by
  obtain ⟨_,mem,h⟩ := or_at.mp on
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  rw [Nat.testBit_and,Bool.and_eq_true,Offset.look_at,Bool.and_eq_true] at h
  obtain ⟨active,old⟩ := prefix_at lt h.1
  exact ⟨_,active,old,column_at h.2.2⟩

theorem check_at {A : Array6} {P D : Finset Point} {v : Point}
    {B T : Board} {S : List Offset} {c : Column} {j : ℕ}
    (checked : boardCheck A P v D B T S = 0)
    (live : B.live.testBit j = true) (mc : c ∈ choices D v)
    (valid : (viable A P v D B.C B.n c).testBit j = true) :
    ∃ u, T.live.testBit u = true ∧ Agrees P (read B.C j) (read T.C u) ∧ read T.C u v = c := by
  have lt := live_lt live
  apply routedMask_at (S:=S) lt
  by_contra neg
  have clash : (boardCheck A P v D B T S).testBit j = true := by
    apply or_at.mpr
    refine ⟨_,List.mem_map.mpr ⟨c,mc,rfl⟩,?_⟩
    simp [laneCheck,Nat.testBit_and,Nat.testBit_xor,ones,Nat.testBit_two_pow_sub_one,
      live,valid,lt]
    simpa using neg
  simp [checked] at clash

end C1484.Seven.Packed
