module
public import LeapsInBounds.Proofs.CoveringDesignTen.Relabel

/-!
# Fixing a pair that occurs three times

A sixteen-block covering must have all degrees equal to eight. The
three blocks on a least frequent pair cover the other eight points
in nine positions. Two rows repeat a single point, and the third is
disjoint from both off the chosen pair.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts
abbrev V := Fin 10
abbrev Family := Finset (Finset V)
variable {B : Family}

theorem degree (hB : IsCovering 10 5 3 B) (x : V) : 8 ≤ deg B x := by
  let pull (b : Finset V) := univ.filter fun i : P => x.succAbove i ∈ b
  have eq (b : Finset V) : (pull b).image x.succAbove = b.erase x := by
    ext a
    simp only [pull,mem_image,mem_filter,mem_univ,true_and,mem_erase]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨Fin.succAbove_ne x z,hz⟩
    · rintro ⟨ne,h⟩
      obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq ne
      exact ⟨z,h,rfl⟩
  refine (CoveringDesignMoments.lower_9_4_2 ((rows B x).image pull) ⟨?_,?_⟩).trans card_image_le
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [← card_image_of_injective _ Fin.succAbove_right_injective,eq,
        card_erase_of_mem (mem_rows.mp hb).2,hB.1 b (mem_rows.mp hb).1]
  · intro T hT
    obtain ⟨b,hb,hs⟩ := hB.2 (insert x (T.image x.succAbove)) (by
      rw [card_insert_of_notMem (by simp),card_image_of_injective _ Fin.succAbove_right_injective,hT])
    exact ⟨_,mem_image_of_mem pull (mem_rows.mpr ⟨hb,hs (mem_insert_self _ _)⟩),
      fun i hi => mem_filter.mpr ⟨mem_univ _,hs (mem_insert_of_mem (mem_image_of_mem _ hi))⟩⟩

structure Regular (B : Family) : Prop where
  cov : IsCovering 10 5 3 B
  size : B.card = 16
  eight : ∀ x, deg B x = 8

theorem regular (hB : IsCovering 10 5 3 B) (small : B.card < 17) : Regular B := by
  have eq (x) : deg B x = 8 := by
    have := point_max hB (degree hB) x
    have := degree hB x
    omega
  have := point_max hB (degree hB) 0
  rw [eq] at this
  exact ⟨hB,by omega,eq⟩

theorem light (h : Regular B) (x : V) : ∃ y, y ≠ x ∧ mult B x y = 3 := by
  by_contra! no
  have lo (y) (hy : y ∈ univ.erase x) : 4 ≤ mult B x y := by
    have ny := (mem_erase.mp hy).1
    have := pairs_three (p := 3) h.cov (by decide) x y ny
    have := no y ny
    omega
  have e := sum_le_sum lo
  rw [others h.cov, h.eight, sum_const, Nat.nsmul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at e
  omega

def proj (f : P → V) (a : Finset V) := univ.filter (fun i => f i ∈ a)
@[simp] theorem proj_mem {f : P → V} {a : Finset V} {i} : i ∈ proj f a ↔ f i ∈ a := by
  simp [proj]

structure Frame (B : Family) (x : V) (f : P → V) : Prop where
  inj : Function.Injective f
  avoid : ∀ i, f i ≠ x
  shared : ∀ a ∈ rows (rows B x) (f 8), ∃ z ∈ fixed, proj f a = pts z

private theorem rotate (A D E : Finset V) (card : A.card = 3) (cd : D.card = 3)
    (ce : E.card = 3) (hu : (A ∪ D ∪ E).card = 8) :
    ∃ U W Z, ({U,W,Z} : Family) = {A,D,E} ∧ (U ∩ W).Nonempty := by
  have h := card_union_add_card_inter (A ∪ D) E
  have k := card_union_add_card_inter A D
  by_cases p : 0 < (A ∩ D).card
  · exact ⟨A,D,E,rfl,card_pos.mp p⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((A ∪ D) ∩ E).card by omega)
  obtain ⟨u,v⟩ := mem_inter.mp hi
  rcases mem_union.mp u with q|q
  · exact ⟨A,E,D,by ext; simp; tauto,i,mem_inter.mpr ⟨q,v⟩⟩
  · exact ⟨D,E,A,by ext; simp; tauto,i,mem_inter.mpr ⟨q,v⟩⟩

def label (o a b c d e g h y : V) (i : P) : V :=
  match i.val with
  | 0 => o | 1 => a | 2 => b | 3 => c | 4 => d | 5 => e | 6 => g | 7 => h | _ => y

private theorem arrange {x y : V} (ne : y ≠ x) (A D E : Finset V)
    (ca : A.card = 3) (cd : D.card = 3) (ce : E.card = 3)
    (hu : A ∪ D ∪ E = (univ.erase x).erase y) (ho : (A ∩ D).Nonempty) :
    ∃ f : P → V, f 8 = y ∧ Function.Injective f ∧ (∀ i, f i ≠ x) ∧
      ∀ R ∈ ({A,D,E} : Family), ∃ z ∈ fixed, (pts z).image f = insert y R := by
  obtain ⟨o,ho⟩ := ho
  obtain ⟨oa,od⟩ := mem_inter.mp ho
  obtain ⟨a,b,_,ea⟩ := card_eq_two.mp (show (A.erase o).card = 2 by rw [card_erase_of_mem oa,ca])
  obtain ⟨c,d,_,ed⟩ := card_eq_two.mp (show (D.erase o).card = 2 by rw [card_erase_of_mem od,cd])
  obtain ⟨e,g,h,_,_,_,ee⟩ := card_eq_three.mp ce
  have ua : A = {o,a,b} := (insert_erase oa).symm.trans (congrArg (insert o) ea)
  have ud : D = {o,c,d} := (insert_erase od).symm.trans (congrArg (insert o) ed)
  let f := label o a b c d e g h y
  have main : ∀ R ∈ ({A,D,E} : Family), ∃ z ∈ fixed, (pts z).image f = insert y R := by
    intro R hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · refine ⟨263,by decide,?_⟩
      rw [show pts 263 = {8,0,1,2} by decide,ua]; simp only [image_insert,image_singleton]; rfl
    · refine ⟨281,by decide,?_⟩
      rw [show pts 281 = {8,0,3,4} by decide,ud]; simp only [image_insert,image_singleton]; rfl
    · refine ⟨480,by decide,?_⟩
      rw [show pts 480 = {8,5,6,7} by decide,ee]; simp only [image_insert,image_singleton]; rfl
  have sub (R) (hr : R ∈ ({A,D,E} : Family)) : insert y R ⊆ univ.image f := by
    obtain ⟨z,_,hz⟩ := main R hr
    rw [← hz]; exact image_mono f (subset_univ _)
  have all : univ.image f = univ.erase x := by
    symm
    refine eq_of_subset_of_card_le ?_ (card_image_le.trans (by simp))
    have eq : univ.erase x = insert y (A ∪ D ∪ E) := by
      rw [hu,insert_erase (mem_erase.mpr ⟨ne,mem_univ y⟩)]
    rw [eq]
    have u := sub A (by simp)
    have v := sub D (by simp)
    have w := sub E (by simp)
    intro i hi
    simp only [mem_insert,mem_union] at hi
    rcases hi with rfl|((p|p)|p)
    · exact u (by simp)
    · exact u (mem_insert_of_mem p)
    · exact v (mem_insert_of_mem p)
    · exact w (mem_insert_of_mem p)
  have inj := card_image_iff.mp (show (univ.image f).card = univ.card by rw [all]; simp)
  refine ⟨f,rfl,fun i j eq => inj (mem_univ i) (mem_univ j) eq,?_,main⟩
  intro i
  have := mem_image_of_mem f (mem_univ i)
  rw [all] at this
  exact (mem_erase.mp this).1

theorem initial_frame (h : Regular B) (x : V) : ∃ f, Frame B x f := by
  obtain ⟨y,ne,hy⟩ := light h x
  let J := rows (rows B x) y
  let rest := fun a : Finset V => (a.erase x).erase y
  let T := (univ.erase x).erase y
  obtain ⟨a,b,c,_,_,_,eq⟩ := card_eq_three.mp (show J.card = 3 from hy)
  have each (d) (hd : d ∈ J) : (rest d).card = 3 := by
    obtain ⟨hd,yd⟩ := mem_rows.mp hd
    obtain ⟨hd,xd⟩ := mem_rows.mp hd
    unfold rest
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,yd⟩),card_erase_of_mem xd,h.cov.1 d hd]
  have all : rest a ∪ rest b ∪ rest c = T := by
    ext z
    constructor
    · simp [T,rest]; tauto
    intro hz
    obtain ⟨zy,hz⟩ := mem_erase.mp hz
    have zx := (mem_erase.mp hz).1
    obtain ⟨d,hd,sub⟩ := h.cov.2 {z,y,x} (by
      rw [card_insert_of_notMem (by simp [zx,zy]),card_pair_eq_two_iff.mpr ne])
    have mem : d ∈ J := mem_rows.mpr ⟨mem_rows.mpr ⟨hd,sub (by simp)⟩,sub (by simp)⟩
    have zz : z ∈ rest d := by simp [rest,zy,zx,show z ∈ d from sub (by simp)]
    rw [eq,mem_insert,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl <;> simp [zz]
  have sz : T.card = 8 := by
    unfold T; rw [card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ y⟩)]; simp
  obtain ⟨A,D,E,ord,inter⟩ := rotate (rest a) (rest b) (rest c)
    (each a (by simp [eq])) (each b (by simp [eq])) (each c (by simp [eq])) (by rw [all,sz])
  have fam : ({A,D,E} : Family) = J.image rest := by rw [ord,eq]; simp
  have size (d) (hd : d ∈ ({A,D,E} : Family)) : d.card = 3 := by
    rw [fam] at hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact each q hq
  have rel : A ∪ D ∪ E = T := by
    rw [← all]
    ext z
    have := congrArg (fun l : Family => ∃ q ∈ l, z ∈ q) ord
    simp at this
    simp; tauto
  obtain ⟨f,fy,inj,avoid,rows'⟩ := arrange ne A D E (size _ (by simp)) (size _ (by simp))
    (size _ (by simp)) rel inter
  refine ⟨f,inj,avoid,?_⟩
  intro d hd
  rw [fy] at hd
  obtain ⟨z,hz,ze⟩ := rows' (rest d) (by rw [fam]; exact mem_image_of_mem rest hd)
  have yd := (mem_rows.mp hd).2
  rw [show insert y (rest d) = d.erase x from insert_erase (mem_erase.mpr ⟨ne,yd⟩)] at ze
  refine ⟨z,hz,?_⟩
  ext i
  have iff' : f i ∈ (pts z).image f ↔ i ∈ pts z := by
    constructor
    · intro h
      obtain ⟨j,hj,eq⟩ := mem_image.mp h
      exact inj eq ▸ hj
    · exact mem_image_of_mem f
  rw [ze,mem_erase] at iff'
  simpa [avoid] using iff'

end LeapsInBounds.Proofs.CoveringDesignTen
