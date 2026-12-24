module
public import LeapsInBounds.Proofs.CoveringDesignThirteen.Degrees
public import LeapsInBounds.Proofs.CoveringDesignThirteen.Cases
public import LeapsInBounds.Proofs.CoveringDesignThirteen.Match

/-!
# The thirteen-point case

Choose two points of degree seven and a point of degree six. After the
eight incidence regions are labeled, the other six minimum points must
give six different six-subsets meeting each other and all three chosen
columns in three rows. Even five such subsets are impossible.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignThirteen
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts CoveringDesignStars CoveringDesignLift

def Spec (u w j t : ℕ) : Prop :=
  (readSet 127).card = 7 ∧ (readSet u).card = 7 ∧ (readSet w).card = 6 ∧
  (readSet 127 ∩ readSet u).card = j ∧ (readSet 127 ∩ readSet w).card = 3 ∧
  (readSet u ∩ readSet w).card = 3 ∧ (readSet 127 ∩ readSet u ∩ readSet w).card = t

instance (u w j t) : Decidable (Spec u w j t) := by unfold Spec; infer_instance

theorem six_cases {j t : ℕ} (val : j = 3 ∨ j = 5 ∨ j = 6)
    (pos : 1 ≤ t) (hi : t ≤ 3) (left : j ≤ t+4) (right : t + 2 ≤ j) :
    ∃ u w, Spec u w j t ∧ test u w = true := by
  rcases val with rfl|rfl|rfl
  · have : t = 1 := by omega
    subst t; exact ⟨1927,2457,by decide +kernel,t31⟩
  · have : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl|rfl|rfl
    · exact ⟨415,993,by decide +kernel,t51⟩
    · exact ⟨415,1699,by decide +kernel,t52⟩
    · exact ⟨415,3591,by decide +kernel,t53⟩
  · have : t = 2 ∨ t = 3 := by omega
    rcases this with rfl|rfl
    · exact ⟨191,963,by decide +kernel,t62⟩
    · exact ⟨191,1799,by decide +kernel,t63⟩

variable {B : Family}

def cols (g : R → Block) (x : V) : Pattern := univ.filter fun i => x ∈ g i

theorem label (h : Tight B) {y z x : V} (ne : y ≠ z) (hy : deg B y = 7)
    (hz : deg B z = 7) (choice : mult B y z = 3 ∨ mult B y z = 5 ∨ mult B y z = 6)
    (hx : x ∈ minima B) :
    ∃ (g : R → Block) (u w : ℕ), Function.Injective g ∧ univ.image g = B ∧
      cols g y = readSet 127 ∧ cols g z = readSet u ∧ cols g x = readSet w ∧ test u w = true := by
  have xn : y ≠ x := by rintro rfl; rw [is_min.mp hx] at hy; omega
  have zn : z ≠ x := by rintro rfl; rw [is_min.mp hx] at hz; omega
  let Y := rows B y
  let Z := rows B z
  let X := rows B x
  have sy : Y.card = 7 := hy
  have sz : Z.card = 7 := hz
  have sx : X.card = 6 := is_min.mp hx
  have xy : (Y ∩ X).card = 3 := by
    unfold Y X; rw [inter_comm,intersection]; exact h.exactPair _ hx _ xn
  have xz : (Z ∩ X).card = 3 := by
    unfold Z X; rw [inter_comm,intersection]; exact h.exactPair _ hx _ zn
  have alt : (Y ∩ Z).card = 3 ∨ (Y ∩ Z).card = 5 ∨ (Y ∩ Z).card = 6 := by
    unfold Y Z; rw [intersection]; exact choice
  let T := Y ∩ Z ∩ X
  have pos : 1 ≤ T.card := by
    unfold T Y Z X
    rw [show rows B y ∩ rows B z ∩ rows B x = rows (rows (rows B y) z) x by ext; simp; tauto]
    exact CoveringDesignLinks.triple h.cov ne.symm
      (mem_erase.mpr ⟨zn.symm,mem_erase.mpr ⟨xn.symm,mem_univ _⟩⟩)
  have hi : T.card ≤ 3 := (card_le_card (inter_subset_inter
    (inter_subset_left (s₁ := Y) (s₂ := Z)) (Subset.refl X))).trans_eq xy
  have left : (Y ∩ Z).card ≤ T.card + 4 := by
    have := card_union_add_card_inter (Y ∩ Z) (Y ∩ X)
    rw [show (Y ∩ Z) ∩ (Y ∩ X) = T by ext; simp [T]; tauto] at this
    have b := card_le_card (show Y ∩ Z ∪ Y ∩ X ⊆ Y from union_subset inter_subset_left inter_subset_left)
    omega
  have right : T.card + 2 ≤ (Y ∩ Z).card := by
    have a := card_union_add_card_inter Y Z
    have b := card_union_add_card_inter (Y ∪ Z) X
    have c := card_union_add_card_inter (Y ∩ X) (Z ∩ X)
    rw [show (Y ∩ X) ∩ (Z ∩ X) = T by ext; simp [T],← union_inter_distrib_right] at c
    have bound : (Y ∪ Z ∪ X).card ≤ 12 :=
      (card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
        (filter_subset _ _))).trans_eq h.size
    omega
  obtain ⟨u,w,⟨a,b,c,d,e,f,l⟩,ok⟩ := six_cases alt pos hi left right
  have byy : B ∩ Y = Y := inter_eq_right.mpr (filter_subset _ _)
  have bzz : B ∩ Z = Z := inter_eq_right.mpr (filter_subset _ _)
  have bxx : B ∩ X = X := inter_eq_right.mpr (filter_subset _ _)
  obtain ⟨g,inj,mem⟩ := threeRows (S := (univ : Pattern)) (T := B) (A := readSet 127)
    (B := Y) (D := readSet u) (E := Z) (F := readSet w) (G := X)
    (by rw [h.size,card_univ,Fintype.card_fin])
    (by rw [univ_inter,byy,sy,a]) (by rw [univ_inter,bzz,sz,b])
    (by rw [univ_inter,bxx,sx,c]) (by rwa [univ_inter,byy])
    (by rw [univ_inter,byy,xy,e]) (by rw [univ_inter,bzz,xz,f])
    (by rwa [univ_inter,byy])
  have all : univ.image g = B := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injOn inj,card_univ,Fintype.card_fin,h.size])
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem j hj).1
  have same (v : V) (a : Pattern) (p : ∀ i, i ∈ a ↔ g i ∈ rows B v) : cols g v = a := by
    ext i
    simp [cols,p i,(mem i (mem_univ _)).1]
  exact ⟨g,u,w,fun i j eq => inj (mem_univ i) (mem_univ j) eq,all,
    same y _ (fun i => (mem i (mem_univ _)).2.1),
    same z _ (fun i => (mem i (mem_univ _)).2.2.1),
    same x _ (fun i => (mem i (mem_univ _)).2.2.2.1),ok⟩

theorem joinOn {m n i : ℕ} (a : On m i) (b : On n i) : On (m &&& n) i := by
  rw [On,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨a,b⟩

theorem screened {a : Pattern} {u w : ℕ} (size : a.card = 6)
    (y : (a ∩ readSet 127).card = 3) (z : (a ∩ readSet u).card = 3)
    (x : (a ∩ readSet w).card = 3) :
    On (allowed 127 u &&& mask 12 w 3) (word a) := by
  unfold allowed
  refine joinOn (joinOn (joinOn ?_ ?_) ?_) ?_
  · have hit := inMask 4095 a
    rwa [show readSet 4095 = univ by decide +kernel,inter_univ,size] at hit
  · have hit := inMask 127 a; rwa [y] at hit
  · have hit := inMask u a; rwa [z] at hit
  · have hit := inMask w a; rwa [x] at hit

theorem limit (u w : ℕ) (ok : test u w = true) (S : Finset Pattern)
    (clique : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → (b ∩ a).card = 3)
    (sub : ∀ a ∈ S, a.card = 6 ∧ (a ∩ readSet 127).card = 3 ∧
      (a ∩ readSet u).card = 3 ∧ (a ∩ readSet w).card = 3) : S.card < 5 := by
  unfold test at ok
  apply excludes 75 5 (allowed 127 u &&& mask 12 w 3) ok S clique
  intro a ha
  obtain ⟨sa,ya,za,xa⟩ := sub a ha
  exact screened (a := a) (u := u) (w := w) sa ya za xa

theorem img {g : R → Block} (all : univ.image g = B) (a : V) :
    (cols g a).image g = rows B a := by
    rw [← all]
    ext b
    simp only [cols,mem_rows,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,rfl⟩,hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,hi,rfl⟩

theorem abstractLimit (u w : ℕ) (ok : test u w = true) (S : Finset V) (size : S.card = 6)
    (c : V → Pattern) (deg6 : ∀ a ∈ S, (c a).card = 6)
    (pair : ∀ a ∈ S, ∀ b, b ≠ a → (c a ∩ c b).card = 3)
    (aux : ∀ a ∈ S, (c a ∩ readSet 127).card = 3 ∧ (c a ∩ readSet u).card = 3 ∧
      (c a ∩ readSet w).card = 3) : False := by
  have unique : Set.InjOn c S := by
    intro a ha b _ eq
    by_contra ne
    have := pair _ ha _ (Ne.symm ne)
    rw [← eq,inter_self,deg6 _ ha] at this
    omega
  have too := limit u w ok (S.image c) (by
    intro a ha b hb diff
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    exact pair _ hc _ (by rintro rfl; contradiction)) (by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    exact ⟨deg6 d hd, aux d hd⟩)
  rw [card_image_of_injOn unique,size] at too
  exact (by decide : ¬ 6 < 5) too

theorem impossible (h : Tight B) (y z x : V) (hy : deg B y = 7) (hz : deg B z = 7)
    (g : R → Block) (u w : ℕ) (inj : Function.Injective g) (all : univ.image g = B)
    (fy : cols g y = readSet 127) (fz : cols g z = readSet u) (fx : cols g x = readSet w)
    (ok : test u w = true) (S : Finset V) (size : S.card = 6)
    (mem : ∀ a ∈ S, a ≠ x ∧ a ∈ minima B) : False := by
  have deg6 (a) (ha : a ∈ S) : (cols g a).card = 6 := by
    rw [← card_image_of_injective _ inj,img all]
    exact is_min.mp (mem _ ha).2
  have pair (a) (ha : a ∈ S) (b) (ne : b ≠ a) : (cols g a ∩ cols g b).card = 3 := by
    rw [← card_image_of_injective _ inj,image_inter _ _ inj,img all,img all,intersection]
    exact h.exactPair _ (mem _ ha).2 _ ne
  apply abstractLimit u w ok S size (cols g) deg6 pair
  intro d hd
  have low := is_min.mp (mem d hd).2
  have ny : y ≠ d := by rintro rfl; rw [low] at hy; contradiction
  have nz : z ≠ d := by rintro rfl; rw [low] at hz; contradiction
  rw [← fy,← fz,← fx]
  exact ⟨pair d hd _ ny, pair d hd _ nz, pair d hd _ (mem d hd).1.symm⟩

theorem lower_13_7_3 : LowerBound 13 7 3 13 := by
  intro B hc
  by_contra! small
  have h := tight hc (by omega)
  obtain ⟨y,z,ne,hy,hz,choice⟩ := high_pair h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (minima B).card by rw [exact_min h]; decide)
  obtain ⟨g,u,w,inj,all,fy,fz,fx,ok⟩ := label h ne hy hz choice hx
  apply impossible h y z x hy hz g u w inj all fy fz fx ok ((minima B).erase x)
  · rw [card_erase_of_mem hx,exact_min h]
  · intro a ha
    exact mem_erase.mp ha

theorem lower_14_8_4 : LowerBound 14 8 4 23 := pointDeletion lower_13_7_3

end LeapsInBounds.Proofs.CoveringDesignThirteen
