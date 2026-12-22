module

public import C1484.SevenRelabel

/-! Eight necessary comparisons at a global maximum.
For each test the two images of each complementary pair are checked in Lean.
No assumption about these permutations generating a group is needed. -/
@[expose] public section
open Finset
namespace C1484.Seven

theorem same_sign (X : Array6) (p : Ren) (i j : Fin 10)
    (hp : (pos i).map p.toEmbedding = pos j)
    (hn : (neg i).map p.toEmbedding = neg j) :
    weight (move p X) i = weight X j := by
  simp only [weight,freq_move,hp,hn]

theorem flip_sign (X : Array6) (p : Ren) (i j : Fin 10)
    (hp : (pos i).map p.toEmbedding = neg j)
    (hn : (neg i).map p.toEmbedding = pos j) :
    weight (move p X) i = -weight X j := by
  simp only [weight,freq_move,hp,hn]
  omega

def move0 : Ren := perm ![1,0,2,4,3,5] ![1,0,2,4,3,5] (by decide) (by decide)

theorem compare0 (X : Array6) :
    score (weights (move move0 X)) =
      objective (weight X 0) (weight X 2) (weight X 1) (-weight X 8) (-weight X 9) := by
  simp only [score,weights]
  rw [same_sign X move0 0 0 (by decide +kernel) (by decide +kernel),
      same_sign X move0 1 2 (by decide +kernel) (by decide +kernel),
      same_sign X move0 2 1 (by decide +kernel) (by decide +kernel),
      flip_sign X move0 4 8 (by decide +kernel) (by decide +kernel),
      flip_sign X move0 5 9 (by decide +kernel) (by decide +kernel)]

def move1 : Ren := perm ![2,3,5,4,1,0] ![5,4,0,1,3,2] (by decide) (by decide)

theorem compare1 (X : Array6) :
    score (weights (move move1 X)) =
      objective (-weight X 2) (-weight X 3) (-weight X 9) (-weight X 1) (-weight X 7) := by
  simp only [score,weights]
  rw [flip_sign X move1 0 2 (by decide +kernel) (by decide +kernel),
      flip_sign X move1 1 3 (by decide +kernel) (by decide +kernel),
      flip_sign X move1 2 9 (by decide +kernel) (by decide +kernel),
      flip_sign X move1 4 1 (by decide +kernel) (by decide +kernel),
      flip_sign X move1 5 7 (by decide +kernel) (by decide +kernel)]

def move2 : Ren := perm ![0,2,1,3,4,5] ![0,2,1,3,4,5] (by decide) (by decide)

theorem compare2 (X : Array6) :
    score (weights (move move2 X)) =
      objective (weight X 0) (weight X 4) (weight X 5) (weight X 1) (weight X 2) := by
  simp only [score,weights]
  rw [same_sign X move2 0 0 (by decide +kernel) (by decide +kernel),
      same_sign X move2 1 4 (by decide +kernel) (by decide +kernel),
      same_sign X move2 2 5 (by decide +kernel) (by decide +kernel),
      same_sign X move2 4 1 (by decide +kernel) (by decide +kernel),
      same_sign X move2 5 2 (by decide +kernel) (by decide +kernel)]

def move3 : Ren := perm ![1,0,2,3,4,5] ![1,0,2,3,4,5] (by decide) (by decide)

theorem compare3 (X : Array6) :
    score (weights (move move3 X)) =
      objective (weight X 0) (weight X 1) (weight X 2) (-weight X 9) (-weight X 8) := by
  simp only [score,weights]
  rw [same_sign X move3 0 0 (by decide +kernel) (by decide +kernel),
      same_sign X move3 1 1 (by decide +kernel) (by decide +kernel),
      same_sign X move3 2 2 (by decide +kernel) (by decide +kernel),
      flip_sign X move3 4 9 (by decide +kernel) (by decide +kernel),
      flip_sign X move3 5 8 (by decide +kernel) (by decide +kernel)]

def move4 : Ren := perm ![1,2,0,5,3,4] ![2,0,1,4,5,3] (by decide) (by decide)

theorem compare4 (X : Array6) :
    score (weights (move move4 X)) =
      objective (weight X 0) (-weight X 7) (-weight X 9) (weight X 3) (weight X 1) := by
  simp only [score,weights]
  rw [same_sign X move4 0 0 (by decide +kernel) (by decide +kernel),
      flip_sign X move4 1 7 (by decide +kernel) (by decide +kernel),
      flip_sign X move4 2 9 (by decide +kernel) (by decide +kernel),
      same_sign X move4 4 3 (by decide +kernel) (by decide +kernel),
      same_sign X move4 5 1 (by decide +kernel) (by decide +kernel)]

def move5 : Ren := perm ![2,1,0,3,5,4] ![2,1,0,3,5,4] (by decide) (by decide)

theorem compare5 (X : Array6) :
    score (weights (move move5 X)) =
      objective (weight X 0) (-weight X 9) (-weight X 7) (weight X 4) (weight X 6) := by
  simp only [score,weights]
  rw [same_sign X move5 0 0 (by decide +kernel) (by decide +kernel),
      flip_sign X move5 1 9 (by decide +kernel) (by decide +kernel),
      flip_sign X move5 2 7 (by decide +kernel) (by decide +kernel),
      same_sign X move5 4 4 (by decide +kernel) (by decide +kernel),
      same_sign X move5 5 6 (by decide +kernel) (by decide +kernel)]

def move6 : Ren := perm ![0,1,2,5,4,3] ![0,1,2,5,4,3] (by decide) (by decide)

theorem compare6 (X : Array6) :
    score (weights (move move6 X)) =
      objective (weight X 0) (weight X 3) (weight X 2) (weight X 6) (weight X 5) := by
  simp only [score,weights]
  rw [same_sign X move6 0 0 (by decide +kernel) (by decide +kernel),
      same_sign X move6 1 3 (by decide +kernel) (by decide +kernel),
      same_sign X move6 2 2 (by decide +kernel) (by decide +kernel),
      same_sign X move6 4 6 (by decide +kernel) (by decide +kernel),
      same_sign X move6 5 5 (by decide +kernel) (by decide +kernel)]

def move7 : Ren := perm ![5,3,2,1,4,0] ![5,3,2,1,4,0] (by decide) (by decide)

theorem compare7 (X : Array6) :
    score (weights (move move7 X)) =
      objective (-weight X 2) (-weight X 5) (-weight X 0) (-weight X 7) (-weight X 1) := by
  simp only [score,weights]
  rw [flip_sign X move7 0 2 (by decide +kernel) (by decide +kernel),
      flip_sign X move7 1 5 (by decide +kernel) (by decide +kernel),
      flip_sign X move7 2 0 (by decide +kernel) (by decide +kernel),
      flip_sign X move7 4 7 (by decide +kernel) (by decide +kernel),
      flip_sign X move7 5 1 (by decide +kernel) (by decide +kernel)]

theorem comparisons (X : Array6) (best : ∀ p : Ren, score (weights (move p X)) ≤ score (weights X)) :
    localMax (weights X) := by
  have h0 := best move0
  rw [compare0] at h0
  have h1 := best move1
  rw [compare1] at h1
  have h2 := best move2
  rw [compare2] at h2
  have h3 := best move3
  rw [compare3] at h3
  have h4 := best move4
  rw [compare4] at h4
  have h5 := best move5
  rw [compare5] at h5
  have h6 := best move6
  rw [compare6] at h6
  have h7 := best move7
  rw [compare7] at h7
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩

theorem maximum_exists (X : Array6) :
    ∃ p : Ren, ∀ q : Ren, score (weights (move q (move p X))) ≤ score (weights (move p X)) := by
  classical
  let : Fintype Ren := Fintype.ofInjective (fun p : Ren => (p : Index → Index))
    (fun _ _ eq => Equiv.ext (congrFun eq))
  obtain ⟨p,_,best⟩ := exists_max_image (univ : Finset Ren)
    (fun p => score (weights (move p X))) ⟨Equiv.refl _,mem_univ _⟩
  refine ⟨p, fun q => ?_⟩
  rw [move_twice]
  exact best _ (mem_univ _)

theorem reaches_target {X : Array6} (h : Common X) :
    ∃ (p : Ren) (k : Fin 7), weights (move p X) = target k := by
  obtain ⟨p,best⟩ := maximum_exists X
  have h' := move_common h p
  exact ⟨p, classify_weights (balance h') (total_mass h') (weight_bound h' 0)
    (weight_bound h' 1) (weight_bound h' 2) (weight_bound h' 4) (weight_bound h' 5)
    (comparisons _ best)⟩

end C1484.Seven
