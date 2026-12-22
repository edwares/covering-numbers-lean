module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.VecNotation

/-!
Ten signed multiplicities, one for each complementary pair of triples.
The coordinates refer to edges 12,13,14,15,23,24,25,34,35,45 in that order.
In each coordinate the positive support contains row 0. The row equations
give zero signed sum at every vertex of the five-vertex graph.
-/
@[expose] public section
namespace C1484.Seven

structure Weights where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ
  deriving DecidableEq

def balanced (z : Weights) : Prop :=
  z.a + z.b + z.c + z.d = 0 ∧ z.a + z.e + z.f + z.g = 0 ∧
  z.b + z.e + z.h + z.i = 0 ∧ z.c + z.f + z.h + z.j = 0 ∧
  z.d + z.g + z.i + z.j = 0

def mass (z : Weights) : ℕ :=
  z.a.natAbs + z.b.natAbs + z.c.natAbs + z.d.natAbs + z.e.natAbs +
  z.f.natAbs + z.g.natAbs + z.h.natAbs + z.i.natAbs + z.j.natAbs

def expand (a b c e f : ℤ) : Weights :=
  ⟨a,b,c,-a-b-c,e,f,-a-e-f,-a-b-c-e-f,a+c+f,a+b+e⟩

theorem recover {z : Weights} (h : balanced z) : expand z.a z.b z.c z.e z.f = z := by
  obtain ⟨a,b,c,d,e,f,g,r,i,j⟩ := z
  simp only [balanced] at h
  simp only [expand, Weights.mk.injEq]
  exact ⟨True.intro,True.intro,True.intro,by omega,True.intro,True.intro,by omega,by omega,by omega,by omega⟩

/-- A linear objective used only to select a labeling of the six rows. -/
def objective (a b c e f : ℤ) : ℤ := -6*a + b + 5*c - 2*e + 2*f

def score (z : Weights) := objective z.a z.b z.c z.e z.f

/-- Each inequality is a comparison with a genuine row permutation.
The comparison proofs are in SevenMoves. -/
abbrev localMax (z : Weights) : Prop :=
  objective z.a z.c z.b (-z.i) (-z.j) ≤ score z ∧
  objective (-z.c) (-z.d) (-z.j) (-z.b) (-z.h) ≤ score z ∧
  objective z.a z.e z.f z.b z.c ≤ score z ∧
  objective z.a z.b z.c (-z.j) (-z.i) ≤ score z ∧
  objective z.a (-z.h) (-z.j) z.d z.b ≤ score z ∧
  objective z.a (-z.j) (-z.h) z.e z.g ≤ score z ∧
  objective z.a z.d z.c z.g z.f ≤ score z ∧
  objective (-z.c) (-z.f) (-z.a) (-z.h) (-z.b) ≤ score z

/-- Order agrees with the seven rows of the supplement's table.
The chosen row labeling is internal to this proof. -/
def target : Fin 7 → Weights := ![
  expand (-3) 0 3 0 0,
  expand (-3) 0 3 1 0,
  expand (-3) 1 2 1 1,
  expand (-3) 1 2 0 1,
  expand (-3) 1 1 1 1,
  expand (-2) 0 2 0 2,
  expand (-2) 1 2 0 1]

def val (r : Fin 7) : ℤ := (r.val : ℤ) - 3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem box : ∀ b c : Fin 7, b ≤ c → ∀ a e : Fin 7,
    0 ≤ -4 * val a + val b - 4 * val c + val e → ∀ f : Fin 7,
    let z := expand (val a) (val b) (val c) (val e) (val f)
    localMax z → mass z = 12 → ∃ k, z = target k := by decide +kernel

theorem value_exists {x : ℤ} (hx : -3 ≤ x ∧ x ≤ 3) : ∃ r, val r = x := by
  refine ⟨⟨(x+3).toNat, by omega⟩,?_⟩
  unfold val
  simp only
  omega

theorem classify_weights {z : Weights} (bal : balanced z) (sz : mass z = 12)
    (ha : -3 ≤ z.a ∧ z.a ≤ 3) (hb : -3 ≤ z.b ∧ z.b ≤ 3)
    (hc : -3 ≤ z.c ∧ z.c ≤ 3) (he : -3 ≤ z.e ∧ z.e ≤ 3)
    (hf : -3 ≤ z.f ∧ z.f ≤ 3) (mx : localMax z) : ∃ k, z = target k := by
  obtain ⟨a,ea⟩ := value_exists ha
  obtain ⟨b,eb⟩ := value_exists hb
  obtain ⟨c,ec⟩ := value_exists hc
  obtain ⟨e,ee⟩ := value_exists he
  obtain ⟨f,ef⟩ := value_exists hf
  have bc := mx.1
  have lim := mx.2.1
  unfold score objective at bc lim
  have step₁ : b ≤ c := by
    unfold val at eb ec
    unfold balanced at bal
    omega
  have step₂ : 0 ≤ -4 * val a + val b - 4 * val c + val e := by
    unfold balanced at bal
    omega
  have cert := box b c step₁ a e step₂ f
  rw [ea,eb,ec,ee,ef,recover bal] at cert
  exact cert mx sz

end C1484.Seven
