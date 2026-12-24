module
public import LeapsInBounds.Proofs.QuadTable

/-! A proof by extension, without relying on a canonical labeling algorithm.
    Good applies to any predicate closed under extensions and relabeling.
    The semantic application is a counterexample in some coordinates. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadTable

structure Perm where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat

def Perm.get (p : Perm) (n : Nat) : Nat :=
  if n = 1 then p.a else if n = 2 then p.b else if n = 4 then p.c else
  if n = 8 then p.d else if n = 16 then p.e else if n = 32 then p.f else p.g

def pack (f : Nat → Bool) :=
  (if f 1 then 1 else 0) + (if f 2 then 2 else 0) + (if f 4 then 4 else 0) +
  (if f 8 then 8 else 0) + (if f 16 then 16 else 0) +
  (if f 32 then 32 else 0) + (if f 64 then 64 else 0)

def Perm.act (p : Perm) (x : Nat) := pack fun a => x &&& p.get a != 0

def Perm.valid (p : Perm) : Bool :=
  axes.all fun i => axes.any fun j => p.get j == i

def carries (p : Perm) (u v : List Nat) : Bool :=
  p.valid && v.all fun t => (u.map p.act).contains t

def more (u : List Nat) (t : Nat) : Bool :=
  !u.contains t && fits u t

def Good (u : List Nat) : Prop :=
  ∀ P : List Nat → Prop,
    (∀ r : Row, r.valid = true → P r.ts →
      ∃ t ∈ triples, more r.ts t = true ∧ P (t :: r.ts)) →
    (∀ (p : Perm) (s v : List Nat), carries p s v = true → P s → P v) →
    P u → False

structure Edge where
  t : Nat
  p : Perm
  next : List Nat

def Ready (es : List Edge) : Prop :=
  match es with
  | [] => True
  | e :: rest => Good e.next ∧ Ready rest

def orbit (u : List Nat) (es : List Edge) : Bool :=
  (triples.all fun t => !more u t || es.any fun e => e.t == t) &&
  es.all fun e => carries e.p (e.t :: u) e.next && e.next.length == u.length + 1

theorem Ready.atEdge {es : List Edge} (a : Ready es) (e : Edge) (h : e ∈ es) :
    Good e.next := by
  induction es with
  | nil => contradiction
  | cons b bs ih =>
    rw [Ready] at a
    rcases List.mem_cons.mp h with rfl | h
    · exact a.1
    exact ih a.2 h

theorem close (r : Row) (es : List Edge)
    (hr : r.valid = true) (he : orbit r.ts es = true) (hs : Ready es) : Good r.ts := by
  intro P add move h
  obtain ⟨t,ht,m,new⟩ := add r hr h
  obtain ⟨cover,check⟩ := Bool.and_eq_true_iff.mp he
  have l := List.all_eq_true.mp cover t ht
  simp only [m,Bool.not_true,Bool.false_or] at l
  obtain ⟨e,ee,eq⟩ := List.any_eq_true.mp l
  have u := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp check e ee)).1
  rw [eq_of_beq eq] at u
  exact hs.atEdge e ee P add move (move e.p _ _ u new)

end LeapsInBounds.Proofs.QuadTable
