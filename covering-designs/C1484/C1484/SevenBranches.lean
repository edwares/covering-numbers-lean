module

public import C1484.SevenClosure
public import C1484.SevenLanding
public import C1484.SevenHigh

/-! Separate the one-sided task by the number of points of weight three. -/
@[expose] public section
open Finset
namespace C1484.Seven.Packed

def SingletonCase (k : Fin 7) (u : Point) : Prop :=
  ∀ X, Admissible (rep k) X → {u} = lowSet X → LeftOrbit k X

def HighCase (k : Fin 7) (u : Point) : Prop :=
  ∀ X, Admissible (rep k) X →
    (∀ i, (X i).card = if i = u then 5 else 4) → LeftOrbit k X

def NoPair (k : Fin 7) : Prop :=
  ∀ X, Admissible (rep k) X → ∀ p ∈ lowPairs k,
    p.1 ∈ lowSet X → p.2 ∈ lowSet X → False

theorem blocked_of_branches (k : Fin 7)
    (one : ∀ i ∈ singletons k, SingletonCase k i)
    (high : ∀ i ∈ singletons k, HighCase k i)
    (many : NoPair k) : PairBlocked k := by
  apply blocked_of_left k
  intro X ax
  obtain ⟨π,hπ,e⟩ := normalize_lows (k:=k) X
  have good := admissible_pull (hπ.preserves (generators_good k)) ax
  apply pull_orbit hπ
  rcases e with empty | ⟨i,hi,low⟩ | ⟨p,hp,hx,hy⟩
  · obtain ⟨τ,hτ,_,u,hu,five,rest⟩ := normalize_high good empty
    apply pull_orbit hτ
    apply high u hu _ (admissible_pull (hτ.preserves (generators_good k)) good)
    intro j
    split
    · next h => rw [h]; exact five
    · next h => exact rest j h
  · exact one i hi _ good low.symm
  · exact (many _ good p hp hx hy).elim

theorem land_high {k : Fin 7} {u : Point} {l : List Switch} {B : Board}
    (ok : landingCheck k l B = 0)
    (full : ∀ X, Admissible (rep k) X →
      (∀ i, (X i).card = if i = u then 5 else 4) →
      ∃ (σ : RowRen) (j : ℕ), B.live.testBit j = true ∧
        Agrees univ (read B.C j) (permSide σ X)) : HighCase k u := by
  intro X a pr
  obtain ⟨σ,j,live,ag⟩ := full X a pr
  obtain ⟨t,ht,eq⟩ := landing_at ok live
  obtain ⟨p,hp,τ,e⟩ := switch_at k l B.C j
  have c : read B.C j = permSide σ X := funext fun i => ag i (mem_univ _)
  refine ⟨p,hp,t,ht,σ.trans τ,?_⟩
  rw [eq,e,c]
  exact fun i => congrFun (permSide_trans σ τ X) (p i)

end C1484.Seven.Packed
