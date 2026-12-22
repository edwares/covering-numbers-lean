module

public import C1484.SevenHighBudgetProof

/-! A shorter Boolean circuit for a new column with exactly four entries. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

structure FourBits where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

def sortedBits (a b c d : ℕ) : FourBits :=
  let x := a ||| b
  let y := c ||| d
  let u := a &&& b
  let v := c &&& d
  let w := x &&& y
  let z := u ||| v
  ⟨x ||| y, w ||| z, w &&& z, u &&& v⟩

def carry (x y c : ℕ) := (x &&& y) ^^^ ((x ^^^ y) &&& c)

def plusBits (s t : Acc) : Acc :=
  let u := s.1
  let v := t.1
  let b := u.a &&& v.a
  let c := carry u.b v.b b
  let d := carry u.c v.c c
  let e := carry u.d v.d d
  let f := carry u.e v.e e
  (⟨u.a ^^^ v.a, u.b ^^^ v.b ^^^ b, u.c ^^^ v.c ^^^ c, u.d ^^^ v.d ^^^ d,
    u.e ^^^ v.e ^^^ e⟩, s.2 ^^^ t.2 ^^^ f)

def rowCount (P : Finset Point) (C : Codes) (r : Fin 7) :=
  acc ((members P).map fun i => C i r)

def cost4 (P : Finset Point) (C : Codes) (r s t u : Fin 7) :=
  let f := rowCount P C
  plusBits (plusBits (f r) (f s)) (plusBits (f t) (f u))

def shared4 (A : Array6) (P : Finset Point) (v z : Point)
    (C : Codes) (N : ℕ) (r s t u : Fin 7) (i : Point) : ℕ :=
  let old := oldUse P C i
  let cap := 7 * highDeg z i - reserve A (insert v P) z i
  let a := sortedBits (C i r) (C i s) (C i t) (C i u)
  let positive := if (A v ∩ A i).card = 1 then a.two else a.one
  let excess := (a.one &&& over (cap-1) old) ||| (a.two &&& over (cap-2) old) |||
                (a.three &&& over (cap-3) old) ||| (a.four &&& over (cap-4) old)
  positive &&& (ones N ^^^ excess)

def quick (A : Array6) (P : Finset Point) (v z : Point)
    (C : Codes) (N : ℕ) (c : Column) :=
  match members c with
  | [r,s,t,u] =>
      let cap := 6 * highDeg z v - reserve A (insert v P) z v
      let old := testAll N (members P) (shared4 A P v z C N r s t u)
      old &&& atMost N cap (cost4 P C r s t u) &&& rowTest P C N c &&&
        orderTest P C N c &&& tripleTest A P v C N c &&& ones N
  | _ => highBudget A P v z C N c &&& viable A P v ∅ C N c

end C1484.Seven.Packed
