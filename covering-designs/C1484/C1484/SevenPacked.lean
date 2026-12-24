module

public import C1484.SevenProjection

/-!
# A bit-parallel demand certificate

Each bit is one pair of extensions on the same labeled point set.
All reductions use kernel arithmetic on natural numbers.
-/

@[expose] public section
open Finset
namespace C1484.Seven.Packed

abbrev Codes := Point → Fin 7 → ℕ

def read (C : Codes) (j : ℕ) : Side :=
  fun i => univ.filter fun r => (C i r).testBit j

def Objects (C : Codes) (n : ℕ) (X : Side) : Prop :=
  ∃ j, j < n ∧ ∃ σ : Equiv.Perm (Fin 7), ∀ i, read C j i = (X i).map σ.toEmbedding

structure Counter where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def push (x : ℕ) (s : Counter) : Counter :=
  let b := x &&& s.a
  let c := b &&& s.b
  let d := c &&& s.c
  let e := d &&& s.d
  ⟨x ^^^ s.a, b ^^^ s.b, c ^^^ s.c, d ^^^ s.d, e ^^^ s.e⟩

def zero : Counter := ⟨0,0,0,0,0⟩

def count (l : List ℕ) := l.foldr push zero

def ge1 (s : Counter) := s.a ||| s.b ||| s.c ||| s.d ||| s.e
def ge3 (s : Counter) := (s.a &&& s.b) ||| s.c ||| s.d ||| s.e
def ge7 (s : Counter) := (s.a &&& s.b &&& s.c) ||| s.d ||| s.e
def ge8 (s : Counter) := s.d ||| s.e
def ge15 (s : Counter) := (s.a &&& s.b &&& s.c &&& s.d) ||| s.e

structure Data where
  L : Codes
  D : Codes
  m : ℕ
  n : ℕ

def ones (n : ℕ) := 2 ^ n - 1

def support {n : ℕ} (A : Point → Finset (Fin n)) (i : Point) :=
  ((List.finRange n).map (fun r => if r ∈ A i then 2 ^ r.val else 0)).foldr (· ||| ·) 0

structure Test where
  core : Point → ℕ
  left : Codes
  right : Codes
  full : ℕ

def tile (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, a => (f a &&& ones n) ||| (tile n f m (a+1) <<< n)

def prep (A : Array6) (B : Data) (a m : ℕ) : Test :=
  ⟨support A,
    fun i r => tile B.n (fun x => if (B.L i r).testBit x then ones B.n else 0) m a,
    fun i r => tile B.n (fun _ => B.D i r) m 0,
    ones (B.n * m)⟩

def four (C : Codes) (i j k z : Point) : ℕ :=
  let f (r : Fin 7) := C i r &&& C j r &&& C k r &&& C z r
  f 0 ||| f 1 ||| f 2 ||| f 3 ||| f 4 ||| f 5 ||| f 6

def quad (T : Test) (i j k z : Point) : ℕ :=
  if (T.core i &&& T.core j &&& T.core k &&& T.core z) != 0 then 0 else
  T.full ^^^ (four T.left i j k z ||| four T.right i j k z)

def memo {α : Type} (f : Point → α) : Point → α :=
  ![f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,f 9,f 10,f 11]

def fast (T : Test) (i j k z : Point) :=
  let a := min i j
  let b := max i j
  let c := min k z
  let d := max k z
  let e := max a c
  let f := min b d
  let q := memo fun r => memo fun s => memo fun t => memo (quad T r s t)
  q (min a c) (min e f) (max e f) (max b d)

def triple (T : Test) (i j k : Point) :=
  if i == j || i == k || j == k then 0 else
  ((List.finRange 12).map fun z =>
    if z == i || z == j || z == k then 0 else fast T i j k z).foldr (· ||| ·) 0

def ordered (T : Test) (i j k : Point) :=
  let a := min i j
  let b := max i j
  let tr := memo fun r => memo fun s => memo (triple T r s)
  tr (min a k) (min b (max a k)) (max b k)

def pc (T : Test) (i j : Point) :=
  let p := memo fun r => memo fun s => count ((List.finRange 12).map (ordered T r s))
  p (min i j) (max i j)

def score (T : Test) (i : Point) :=
  count (((List.finRange 12).map fun j => ge1 (pc T i j)) ++
         ((List.finRange 12).map fun j => ge7 (pc T i j)))

def result (T : Test) :=
  let lows := (List.finRange 12).map fun i => ge8 (score T i)
  let highs := (List.finRange 12).map fun i => ge15 (score T i)
  lows.foldr (· &&& ·) (ge3 (count highs))

def check (A : Array6) (B : Data) (a m : ℕ) : Bool :=
  result (prep A B a m) == ones (B.n * m)

end C1484.Seven.Packed
