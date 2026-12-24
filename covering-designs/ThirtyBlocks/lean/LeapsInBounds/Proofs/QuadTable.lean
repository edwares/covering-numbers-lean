module
/-! Executable part of the seven-position proof. All operations on
    closed input are intended for evaluation by the Lean kernel. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadTable

def axes : List Nat := [1,2,4,8,16,32,64]

def wt (x : Nat) := (axes.filter (fun p => x &&& p != 0)).length

def triples : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112]

def big : List Nat := [15,23,27,29,30,31,39,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63,71,75,77,78,79,83,85,86,87,89,90,91,92,93,94,95,99,101,102,103,105,106,107,108,109,110,111,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127]

def fits (u : List Nat) (x : Nat) : Bool := u.all fun t => x &&& t != 0

abbrev Mix := List (Nat × Nat)

structure Row where
  ts : List Nat
  d : Nat
  y : List (Nat × Int)
  mix : List (Nat × Mix)
  cuts : List (Nat × Nat)
  base : Int
  sharp : Bool

def Row.terms (r : Row) (t : Nat) : Mix :=
  if r.d = 0 then [] else if r.d = 1 then [(8,1)]
  else (r.mix.lookup t).getD []

def price (x : Nat) (c : Nat × Int) : Int :=
  if x &&& c.1 = 0 then -c.2 else c.2

def charge (x : Nat) (c : Nat × Nat) : Int :=
  c.2 * ((if x = c.1 then (32:Int) else 0) + (if x = 127 then 14 else 0) - 7)

def tangent (x t : Nat) (a : Nat × Nat) : Int :=
  (a.2:Int) * ((if x = t then 64*(a.1:Int)-256 else 0) -
    (if x &&& t = t then 2*(a.1:Int)*a.1 else 0))

def Row.linear (r : Row) (x : Nat) : Int :=
  if r.d = 0 then 0 else
    (r.ts.map fun t => ((r.terms t).map (tangent x t)).sum).sum

def Row.cost (r : Row) (x : Nat) : Int :=
  2*(r.linear x + (r.cuts.map (charge x)).sum) - (r.y.map (price x)).sum

def Row.validAt (r : Row) (x : Nat) : Bool :=
  decide (r.base ≤ r.cost x) &&
    (!r.sharp || decide (0 < r.cost x) ||
       x == 127 || wt x == 3 || (wt x == 4 && r.ts.any (fun t => x &&& t == t)))

def Row.valid (r : Row) : Bool :=
  (r.ts.all fun t => triples.contains t) &&
  (decide r.ts.Nodup) &&
  (r.y.all fun a => axes.contains a.1) &&
  (r.cuts.all fun c => c.1 < 128 && wt c.1 == 4) &&
  (r.ts.all fun t => ((r.terms t).map Prod.snd).sum == r.d) &&
  (r.ts.all r.validAt) &&
  (big.all fun x => !fits r.ts x || r.validAt x) &&
  (if r.sharp then r.d == 1 && r.base == 0
   else decide (0 < 66*r.base + ((127 :: r.ts).map fun t => r.cost t - r.base).sum))

end LeapsInBounds.Proofs.QuadTable
