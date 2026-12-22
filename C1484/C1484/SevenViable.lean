module

public import C1484.SevenPackedBits
public import C1484.SevenCatalog

/-! Bit-parallel filters on a bank of partial one-sided configurations. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

abbrev Acc := Counter × ℕ

def push6 (x : ℕ) (s : Acc) : Acc :=
  let t := s.1
  ⟨push x t, (x &&& t.a &&& t.b &&& t.c &&& t.d &&& t.e) ^^^ s.2⟩

def acc (l : List ℕ) : Acc := l.foldr push6 (zero, 0)

def more (n p x y : ℕ) :=
  if n % (p+p) < p then x ||| y else x &&& y

def over (n : ℕ) (s : Acc) : ℕ :=
  if 64 ≤ n then 0 else
  let t := s.1
  more n 32 s.2 (more n 16 t.e (more n 8 t.d (more n 4 t.c
    (more n 2 t.b (more n 1 t.a 0)))))

def atMost (N n : ℕ) (s : Acc) := ones N ^^^ over n s

def atLeast (N n : ℕ) (s : Acc) :=
  if n = 0 then ones N else over (n-1) s

def testAll {α : Type} (N : ℕ) (l : List α) (f : α → ℕ) :=
  (l.map f).foldr (· &&& ·) (ones N)

def someBit {α : Type} (l : List α) (f : α → ℕ) :=
  (l.map f).foldr (· ||| ·) 0

def members {n : ℕ} (p : Finset (Fin n)) :=
  (List.finRange n).filter fun i => i ∈ p

def rowTest (P : Finset Point) (C : Codes) (N : ℕ) (c : Column) :=
  testAll N (List.finRange 7) fun r =>
    let s := acc ((members P).map fun i => C i r)
    let inc := if r ∈ c then 1 else 0
    atMost N (7-inc) s &&& atLeast N (7-(11-P.card)-inc) s

def orderTest (P : Finset Point) (C : Codes) (N : ℕ) (c : Column) :=
  testAll N (List.finRange 7) fun r =>
    if r ∈ c then ones N else
    testAll N (members c) fun s =>
      if r < s then someBit (members P) (fun i => C i r ^^^ C i s)
      else ones N

def remaining (P : Finset Point) (v : Point) (D : Finset Point) :=
  ((List.finRange 12).map fun i =>
    if i ∈ insert v P then 0 else if i ∈ D then 3 else 4).sum

def total (P : Finset Point) (C : Codes) :=
  acc ((members P).flatMap fun i => (List.finRange 7).map (C i))

def budgetTest (P : Finset Point) (v : Point) (D : Finset Point)
    (C : Codes) (N : ℕ) (c : Column) :=
  let min := remaining P v D + c.card
  if min ≤ 49 then atMost N (49-min) (total P C) else 0

def pairTest (A : Array6) (P : Finset Point) (v : Point) (D : Finset Point)
    (C : Codes) (N : ℕ) (c : Column) :=
  testAll N (members P) fun i =>
    let s := acc ((members c).map (C i))
    let k := 3-(A v ∩ A i).card
    atLeast N k s &&& (if v ∈ D ∨ i ∈ D then atMost N k s else ones N)

def tripleTest (A : Array6) (P : Finset Point) (v : Point)
    (C : Codes) (N : ℕ) (c : Column) :=
  testAll N (members P) fun i =>
  testAll N (members P) fun j =>
    if i < j ∧ (A v ∩ A i ∩ A j).card = 0 then
      someBit (members c) (fun r => C i r &&& C j r)
    else ones N

def viable (A : Array6) (P : Finset Point) (v : Point) (D : Finset Point)
    (C : Codes) (N : ℕ) (c : Column) : ℕ :=
  rowTest P C N c &&& orderTest P C N c &&& budgetTest P v D C N c &&&
    pairTest A P v D C N c &&& tripleTest A P v C N c &&& ones N

end C1484.Seven.Packed
