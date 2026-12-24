module
public import C1484.SevenPackedAll
public import C1484.SevenGenerators

/-!
# Packed catalog transport

A sequence of conditional shifts reads the same source index in every
bit plane. A sentinel plane certifies the index is in range. Conditional
row transpositions change the seven row labels independently in each lane.
-/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

abbrev Shift := ℕ × ℕ
abbrev RowSwitch := Fin 7 × Fin 7 × ℕ
abbrev Routing := List Shift × List RowSwitch

def select (m x y : ℕ) := y ^^^ ((x ^^^ y) &&& m)

def layer (s : Shift) (w : ℕ) :=
  select s.2 (w >>> s.1) (select (s.2 <<< s.1) (w <<< s.1) w)

def gather (l : List Shift) (w : ℕ) := l.foldr layer w

def table7 (f : Fin 7 → ℕ) : Fin 7 → ℕ := ![f 0,f 1,f 2,f 3,f 4,f 5,f 6]

def rowLayer (s : RowSwitch) (f : Fin 7 → ℕ) :=
  table7 fun r => select s.2.2 (f (Equiv.swap s.1 s.2.1 r)) (f r)

def shuffle (l : List RowSwitch) (f : Fin 7 → ℕ) := l.foldr rowLayer f

def routed (p : Routing) (D : Codes) (i : Point) :=
  shuffle p.2 (table7 fun r => gather p.1 (D i r))

def equalOn (m : ℕ) (p : Routing) (D C : Codes) (g : Point → Point) : Bool :=
  (List.finRange 12).all fun i => (List.finRange 7).all fun r =>
    (ones m &&& routed p D i r) == C (g i) r

def routingOK (p : Routing) (C : Codes) (m : ℕ) (D : Codes) (n : ℕ) (g : Point → Point) :=
  ((ones m &&& gather p.1 (ones n)) == ones m) && equalOn m p D C g

def inclusionOK (p : Routing) (B : Data) :=
  routingOK p B.L B.m B.D B.n id

def generatorOK (p : Routing) (B : Data) (g : Equiv.Perm Point) :=
  routingOK p B.D B.n B.D B.n g.symm

end C1484.Seven.Packed
