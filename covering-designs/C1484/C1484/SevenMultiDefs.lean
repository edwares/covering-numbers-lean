module
public import C1484.SevenLowOrbits
public import C1484.SevenViableStep

/-!
# Two degree-three columns

Order these columns first and retain just the rows they meet.
In each remaining column both intersection sizes are forced.
A bit position enumerates one choice in each projected column.
-/
@[expose] public section
open Finset
open C1484.Seven.Packed
namespace C1484.Seven.Multi

def first : Column := {0,1,2}

def second (h : ℕ) : Column :=
  if h = 1 then {0,1,3} else if h = 2 then {0,3,4} else {3,4,5}

def domain (A : Array6) (x y : Point) (B D : Column) (i : Point) : List Column :=
  if i = x then [B] else if i = y then [D] else
    ((members (B ∪ D)).sublists.map List.toFinset).filter fun c =>
      (A x ∩ A i).card + (B ∩ c).card = 3 ∧
      (A y ∩ A i).card + (D ∩ c).card = 3 ∧
      (0 < (A x ∩ A y ∩ A i).card ∨ 0 < (B ∩ D ∩ c).card)

abbrev Domains := Point → List Column

def aligned (B D c : Column) : Prop :=
  ∀ r s : Fin 7, r < s → (r ∈ B ↔ s ∈ B) → (r ∈ D ↔ s ∈ D) → s ∈ c → r ∈ c

instance (B D c : Column) : Decidable (aligned B D c) := by
  unfold aligned
  infer_instance

def anchor (F : Domains) (z : Point) (B D : Column) : Domains :=
  fun i => if i = z then (F i).filter (fun c => aligned B D c) else F i

def lanes (F : Domains) : List Point → ℕ
  | [] => 1
  | v :: vs => lanes F vs * (F v).length

def table (F : Domains) : List Point → Codes
  | [] => fun _ _ => 0
  | v :: vs => fun i r =>
    let n := lanes F vs
    tile n (fun k => if i = v then if r ∈ (F v).getD k ∅ then ones n else 0
      else table F vs i r) (F v).length 0

def widthTest (C : Codes) (n : ℕ) (V : Column) : ℕ :=
  testAll n (members V) fun r =>
    let s := acc ((members (univ : Finset Point)).map fun i => C i r)
    atMost n 7 s &&& atLeast n 7 s

def absent (A : Array6) (C : Codes) (n : ℕ) (V : Column) (i j k : Point) : ℕ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (A i ∩ A j ∩ A k).card = 0 then
    ones n ^^^ someBit (members V) (fun r => C i r &&& C j r &&& C k r)
  else 0

def protectedMask (A : Array6) (C : Codes) (n : ℕ) (V : Column) (i : Point) :=
  ones n ^^^ someBit (List.finRange 12) (fun j =>
    someBit (List.finRange 12) (fun k => if j < k then absent A C n V i j k else 0))

def neighbor (A : Array6) (C : Codes) (n : ℕ) (V : Column) (i j : Point) :=
  someBit (List.finRange 12) (fun k => absent A C n V i j k)

def deg (A : Array6) (C : Codes) (n : ℕ) (V : Column) (i : Point) :=
  acc ((members (univ : Finset Point)).map (neighbor A C n V i))

def totalTest (A : Array6) (C : Codes) (n : ℕ) (V : Column) : ℕ :=
  let d := deg A C n V
  let pts := members (univ : Finset Point)
  let s := acc ((pts.map (fun i => over 0 (d i))) ++ (pts.map (fun i => over 6 (d i))))
  atMost n ((7 - V.card) * 7) s

def check (A : Array6) (x y z : Point) (B D : Column) :=
  let F := anchor (domain A x y B D) z B D
  let V := B ∪ D
  let n := lanes F (List.finRange 12)
  if n = 0 then 0 else
  let C := table F (List.finRange 12)
  let fitting := widthTest C n V &&& protectedMask A C n V x &&& protectedMask A C n V y
  if fitting = 0 then 0 else fitting &&& totalTest A C n V

def run (k : Fin 7) (x y z : Point) :=
  check (rep k) x y z first (second ((rep k x) ∩ (rep k y)).card)

end C1484.Seven.Multi
