module

public import C1484.SevenRealize
public import C1484.SevenCensus

/-!
Exact counts of the multisets before permuting the six rows.
Two common arrays with the same signed multiplicities differ only
by a permutation of the twelve columns.
-/
@[expose] public section
open Finset
namespace C1484.Seven

abbrev Code := Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7

def encode (p : Code) := form p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem val_inj : Function.Injective val := by
  intro i j h
  unfold val at h
  omega

theorem encode_inj : Function.Injective encode := by
  rintro ⟨a,b,c,e,f⟩ ⟨a',b',c',e',f'⟩ eq
  simp only [encode,form,expand,Weights.mk.injEq] at eq
  obtain ⟨ha,hb,hc,_,he,hf,_⟩ := eq
  rw [val_inj ha,val_inj hb,val_inj hc,val_inj he,val_inj hf]

def patterns : Finset Weights := (univ.image encode).filter fun z => mass z = 12

def orbit (k : Fin 7) := patterns.filter fun z => m4 z = fourth k

theorem mem_patterns (z : Weights) : z ∈ patterns ↔ ∃ X, Common X ∧ weights X = z := by
  constructor
  · intro hz
    obtain ⟨hin,sz⟩ := mem_filter.mp hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hin
    exact realize (balanced_expand _ _ _ _ _) sz
  · rintro ⟨X,h,rfl⟩
    refine mem_filter.mpr ⟨?_,total_mass h⟩
    obtain ⟨a,ha⟩ := value_exists (weight_bound h 0)
    obtain ⟨b,hb⟩ := value_exists (weight_bound h 1)
    obtain ⟨c,hc⟩ := value_exists (weight_bound h 2)
    obtain ⟨e,he⟩ := value_exists (weight_bound h 4)
    obtain ⟨f,hf⟩ := value_exists (weight_bound h 5)
    refine mem_image.mpr ⟨(a,b,c,e,f),mem_univ _,?_⟩
    simp only [encode,form,ha,hb,hc,he,hf]
    exact recover (balance h)

theorem same_multiset {X Y : Array6} (h : Common X) (g : Common Y) :
    weights X = weights Y ↔ ∃ π : Equiv.Perm Vertex, ∀ i, X i = Y (π i) := by
  refine ⟨match_points h g,?_⟩
  rintro ⟨π,hπ⟩
  have same (s : Support) : freq X s = freq Y s := by
    simp only [freq,card_eq_sum_ones,sum_filter]
    exact Fintype.sum_equiv π _ _ (fun i => by rw [hπ])
  simp only [weights,weight,same]

theorem fourth_moment {X : Array6} (h : Common X) : m4 (weights X) = moment X := by
  have s := by_type h (fun t => freq X t ^ 3)
  have term (k : Fin 10) :
      freq X (pos k) * freq X (pos k) ^ 3 + freq X (neg k) * freq X (neg k) ^ 3 =
        (weight X k).natAbs ^ 4 := by
    unfold weight
    rw [← Nat.pow_succ',← Nat.pow_succ']
    rcases exclusive h k with he|he <;> simp [he]
  simp only [term,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at s
  simp only [m4,weights,Nat.add_assoc]
  exact s

theorem mem_orbit (k : Fin 7) (z : Weights) :
    z ∈ orbit k ↔ ∃ X, Common X ∧ weights X = z ∧ Iso X (rep k) := by
  rw [orbit,mem_filter,mem_patterns]
  constructor
  · rintro ⟨⟨X,h,rfl⟩,eq⟩
    obtain ⟨j,hj,_⟩ := classification h
    have key : j = k := by
      apply distinguish
      rw [← moment_iso hj,← fourth_moment h,eq,moment_rep]
    exact ⟨X,h,rfl,key ▸ hj⟩
  · rintro ⟨X,h,rfl,iso⟩
    exact ⟨⟨X,h,rfl⟩,(fourth_moment h).trans ((moment_iso iso).trans (moment_rep k))⟩

theorem count_codes (test : Weights → ℕ) :
    (∑ z ∈ univ.image encode, test z) = countBox test := by
  rw [sum_image encode_inj.injOn]
  simp only [Code,Fintype.sum_prod_type,encode,countBox]

theorem patterns_card : patterns.card = 980 := by
  rw [patterns,card_eq_sum_ones,sum_filter]
  exact (count_codes allHits).trans census_total

theorem orbit_card (k : Fin 7) : (orbit k).card = orbitSize k := by
  rw [orbit,patterns,card_eq_sum_ones,sum_filter,sum_filter]
  exact (count_codes (oneHit k)).trans (census_table k)

end C1484.Seven
