module
public import LeapsInBounds.Proofs.QuadFamily
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Gluing two single-link descriptions over their common positions.
    The order of the rows and the within-line permutations remain arbitrary. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadAlign
open Finset LeapsInBounds.CoveringDesign QuadLower QuadLinks QuadCut QuadMarked QuadFamily

abbrev Rows := Finset (Finset (Fin 33))
variable {A : Rows} {u w : Fin 33} {n : ℕ}

/-- All row sets mentioned in a local profile are contained in the link of
    one of the two marked points. C is the common restriction. -/
def traces (A : Rows) (u : Fin 33) (p : Fin n → Fin 33) (i : Fin n) :=
  link A u (p i)

def common (X Y : Fin n → Rows) (i : Fin n) := X i ∩ Y i

def fibre (C : Fin n → Rows) (T : Rows) := univ.filter (fun i => C i = T)

theorem inFibre {C : Fin n → Rows} {T : Rows} {i : Fin n} :
    i ∈ fibre C T ↔ C i = T := by simp [fibre]

theorem joined (p : Fin n → Fin 33) (i : Fin n) :
    first A u w p i = traces A u p i ∪ traces A w p i := by
  ext; simp only [first,front,traces,link,mem_inter,mem_union]; grind

theorem commonEq (p : Fin n → Fin 33) (i : Fin n) :
    common (traces A u p) (traces A w p) i = link A u w ∩ col A (p i) := by
  ext; simp only [common,traces,link,mem_inter]; grind

theorem symm (X Y : Fin n → Rows) : common Y X = common X Y := by
  funext i; exact inter_comm _ _

theorem cardOne (hA : IsCovering 33 17 4 A) (hu : u ∈ low A) (hw : w ∈ low A)
    {p : Fin n → Fin 33} (out : ∀ i, p i ≠ u ∧ p i ≠ w) (i : Fin n) :
    (first A u w p i).card + (common (traces A u p) (traces A w p) i).card = 14 := by
  rw [commonEq]
  exact frontCount (by decide) (by decide) hA hu hw (out i).1 (out i).2

theorem cardTwo (A : Rows) (u w : Fin 33) (p : Fin n → Fin 33) (i j : Fin n) :
    let X := traces A u p
    let Y := traces A w p
    let C := common X Y
    (first A u w p i ∩ first A u w p j).card + (C i ∩ C j).card =
      (X i ∩ X j).card + (Y i ∩ Y j).card := by
  intro X Y C
  have f : first A u w p i ∩ first A u w p j = X i ∩ X j ∪ Y i ∩ Y j := by
    ext; simp only [X,Y,first,front,traces,link,mem_inter,mem_union]; grind
  have t : C i ∩ C j = X i ∩ X j ∩ (Y i ∩ Y j) := by
    ext; simp only [C,common,mem_inter]; grind
  rw [f,t,card_union_add_card_inter]

def rigid (X C : Fin 31 → Rows) : Prop :=
  ∀ i j, (C i).card = 3 → (fibre C (C i)).card = 4 → C j ≠ C i →
    (X i ∩ X j).card ≤ 3

/-- On marking a class smaller than four, P is intrinsic by trace size and
    fibre size. v chooses one witness per matched four-trace. -/
structure Light (X C : Fin 31 → Rows) where
  T : Fin 4 → Rows
  v : Fin 4 → Fin 31
  distinct : Function.Injective T
  diff : Function.Injective v
  triple (g) : (T g).card = 3
  four (g) : (fibre C (T g)).card = 4
  mates (g) : (univ.filter (fun i => T g ⊂ C i)).card = 3
  inside (g) : T g ⊂ C (v g)
  sizeV (g) : (C (v g)).card = 4
  bound : rigid X C

theorem matchSmall (hA : IsCovering 33 17 4 A) (hu : u ∈ low A) (hw : w ∈ low A)
    {p : Fin 31 → Fin 33} (out : ∀ i, p i ≠ u ∧ p i ≠ w)
    (a : Light (traces A u p) (common (traces A u p) (traces A w p)))
    (b : rigid (traces A w p) (common (traces A u p) (traces A w p))) :
    Nonempty (Small (first A u w p)) := by
  let X := traces A u p
  let Y := traces A w p
  let C := common X Y
  let P := fun g => fibre C (a.T g)
  let Q := fun g => univ.filter (fun i => a.T g ⊂ C i)
  have str (g i) (hi : i ∈ P g) : C i = a.T g := inFibre.mp hi
  have sz (g i) (hi : i ∈ P g) : (C i).card = 3 := by rw [str g i hi,a.triple]
  have uniq (i) (g l : Fin 4) (hg : i ∈ P g ∨ i = a.v g)
      (hl : i ∈ P l ∨ i = a.v l) : g = l := by
    rcases hg with hg|hg <;> rcases hl with hl|hl
    · exact a.distinct ((str g i hg).symm.trans (str l i hl))
    · have := sz g i hg
      rw [hl] at this
      exact absurd (this.symm.trans (a.sizeV l)) (by decide)
    · have := sz l i hl
      rw [hg] at this
      exact absurd (this.symm.trans (a.sizeV g)) (by decide)
    exact a.diff (hg.symm.trans hl)
  have labels (i) : ∃ l : Fin 4, ∀ g, i ∈ P g ∨ i = a.v g → l = g := by
    by_cases e : ∃ g, i ∈ P g ∨ i = a.v g
    · obtain ⟨l,hl⟩ := e
      exact ⟨l,fun g => uniq i l g hl⟩
    exact ⟨0,fun g h => False.elim (e ⟨g,h⟩)⟩
  let f i := Classical.choose (labels i)
  have spec (i g) : i ∈ P g ∨ i = a.v g → f i = g := Classical.choose_spec (labels i) g
  have estimate (g i j) (hi : i ∈ P g) (ne : C j ≠ C i) :
      (first A u w p i ∩ first A u w p j).card + (C i ∩ C j).card ≤ 6 := by
    have count : (fibre C (C i)).card = 4 := by rw [str g i hi]; exact a.four g
    have d := cardTwo A u w p i j
    change _ + (C i ∩ C j).card = _ at d
    rw [d]
    exact Nat.add_le_add (a.bound i j (sz g i hi) count ne) (b i j (sz g i hi) count ne)
  have len (i) : (first A u w p i).card + (C i).card = 14 := cardOne hA hu hw out i
  refine ⟨⟨P,Q,a.v,f,a.four,a.mates,?_,fun g => mem_filter.mpr ⟨mem_univ _,a.inside g⟩,
    fun g i h => spec i g (.inl h),fun g => spec _ g (.inr rfl),?_,?_,?_,?_⟩⟩
  · intro g i hi hj
    exact (mem_filter.mp hj).2.2 (str g i hi).subset
  · intro g i hi
    have := len i
    rw [sz g i hi] at this
    omega
  · intro g
    have := len (a.v g)
    have e : (C (a.v g)).card = 4 := a.sizeV g
    omega
  · intro g i j hi hj
    have e : C i ⊂ C j := by rw [str g i hi]; exact (mem_filter.mp hj).2
    have q := estimate g i j hi (fun h => e.2 h.subset)
    rw [inter_eq_left.mpr e.1,sz g i hi] at q
    omega
  intro g i j hi hj
  have q := estimate g i j hi (fun h => hj (inFibre.mpr (h.trans (str g i hi))))
  have e : C i ∩ C j = col A u ∩ col A w ∩ col A (p i) ∩ col A (p j) := by
    ext; simp only [C,common,X,Y,traces,link,mem_inter]; grind
  rw [e] at q
  have := meet4 (by decide) hA u w (p i) (p j)
  omega

def through (C : Fin 28 → Rows) (r : Finset (Fin 33)) := univ.filter (fun i => r ∈ C i)

/-- Data at any one common row r in one marked link. Choose the line I
    joining r to that link's centre (any pencil line if they agree).
    Half of each other line through r has a common type. -/
structure ChoiceAt (X C : Fin 28 → Rows) (r : Finset (Fin 33)) where
  a : Fin 28
  b : Fin 28
  c : Fin 28
  J : Finset (Fin 28)
  K : Finset (Fin 28)
  hj : J.card = 2
  hk : K.card = 2
  jLine (j) : j ∈ J → C j = C b
  kLine (l) : l ∈ K → C l = C c
  ia : r ∈ C a
  jb : r ∈ C b
  kc : r ∈ C c
  ab : C a ≠ C b
  ac : C a ≠ C c
  bc : C b ≠ C c
  pencil (i j) : C i = C a → C j ≠ C i → (X i ∩ X j).card ≤ 3
  meet (j l i) : j ∈ J → l ∈ K → C i = C a → X j ∩ X l ∩ X i ⊆ {r}

/-- Single-link information when the marked class is full. -/
structure Heavy (X C : Fin 28 → Rows) (A₀ : Rows) where
  centre : Finset (Fin 33)
  mem : centre ∈ A₀
  lines (i) : (C i).card = 3
  four (i) : (fibre C (C i)).card = 4
  twelve : (through C centre).card = 12
  pairs (i j) : C i ≠ C j → (X i ∩ X j).card ≤ 4
  pencil (i j) : centre ∈ C i → C i ≠ C j → (X i ∩ X j).card ≤ 3
  meet (j l i) : centre ∈ C j → centre ∈ C l → centre ∈ C i →
    C j ≠ C l → C j ≠ C i → C l ≠ C i → X j ∩ X l ∩ X i ⊆ {centre}
  choose (r) : r ∈ A₀ → Nonempty (ChoiceAt X C r)

theorem matchFull (hA : IsCovering 33 17 4 A) (hu : u ∈ low A) (hw : w ∈ low A)
    {p : Fin 28 → Fin 33} (out : ∀ i, p i ≠ u ∧ p i ≠ w)
    (a : Heavy (traces A u p) (common (traces A u p) (traces A w p)) (link A u w))
    (b : Heavy (traces A w p) (common (traces A u p) (traces A w p)) (link A u w)) :
    Nonempty (Pencil (first A u w p)) := by
  let C := common (traces A u p) (traces A w p)
  let r := a.centre
  obtain ⟨b'⟩ := b.choose r a.mem
  let I := fibre C (C b'.a)
  let N := through C r
  let E := I ∪ (univ \ N)
  have ii (i) (hi : i ∈ I) : C i = C b'.a := inFibre.mp hi
  have ij (j) (hj : j ∈ b'.J) : C j = C b'.b := b'.jLine j hj
  have ik (l) (hl : l ∈ b'.K) : C l = C b'.c := b'.kLine l hl
  have ri (i) (hi : i ∈ I) : r ∈ C i := by rw [ii i hi]; exact b'.ia
  have rj (j) (hj : j ∈ b'.J) : r ∈ C j := by rw [ij j hj]; exact b'.jb
  have rk (l) (hl : l ∈ b'.K) : r ∈ C l := by rw [ik l hl]; exact b'.kc
  have miss (i) (hi : i ∈ E) (no : i ∉ I) : r ∉ C i :=
    fun h => (mem_sdiff.mp ((mem_union.mp hi).resolve_left no)).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hi : I.card = 4 := a.four _
  have he : E.card = 20 := by
    have d : Disjoint I (univ \ N) := disjoint_left.mpr (fun i h g =>
      (mem_sdiff.mp g).2 (mem_filter.mpr ⟨mem_univ _,ri i h⟩))
    have n : N.card = 12 := a.twelve
    unfold E
    rw [card_union_of_disjoint d,hi,card_sdiff_of_subset (subset_univ _),n,card_univ,Fintype.card_fin]
  have jk (j) (hj : j ∈ b'.J) (l) (hl : C l = C b'.c) : C j ≠ C l := by
    rw [ij j hj,hl]; exact b'.bc
  have ce (i) (h : i ∈ b'.J ∪ b'.K) (e : i ∈ E) : False := by
    rcases mem_union.mp h with hj|hl
    · exact b'.ab ((ii i (by by_contra q; exact miss i e q (rj i hj))).symm.trans (ij i hj))
    exact b'.ac ((ii i (by by_contra q; exact miss i e q (rk i hl))).symm.trans (ik i hl))
  have left : ¬ fibre C (C b'.c) ⊆ b'.K := by
    intro h
    have t := card_le_card h
    have q : (fibre C (C b'.c)).card = 4 := a.four _
    rw [q,b'.hk] at t
    contradiction
  obtain ⟨z,hz,zk⟩ := not_subset.mp left
  have zline := inFibre.mp hz
  have rz : r ∈ C z := by rw [zline]; exact b'.kc
  have zc : z ∉ b'.J ∪ b'.K :=
    fun h => (mem_union.mp h).elim (fun j => jk z j z zline rfl) zk
  have ze : z ∉ E := fun e =>
    b'.ac ((ii z (by by_contra q; exact miss z e q rz)).symm.trans zline)
  let F := first A u w p
  have commonPair (i j : Fin 28) : 1 ≤ (C i ∩ C j).card := by
    have e : C i ∩ C j = col A u ∩ col A w ∩ col A (p i) ∩ col A (p j) := by
      ext; simp only [C,common,traces,link,mem_inter]; grind
    rw [e]
    exact meet4 (by decide) hA _ _ _ _
  have one (j l i) (hj : j ∈ b'.J) (hl : l ∈ b'.K) (h : i ∈ I) :
      F j ∩ F l ∩ F i ⊆ {r} := by
    have ji : C j ≠ C i := by rw [ij j hj,ii i h]; exact Ne.symm b'.ab
    have li : C l ≠ C i := by rw [ik l hl,ii i h]; exact Ne.symm b'.ac
    have s := a.meet j l i (rj j hj) (rk l hl) (ri i h) (jk j hj l (ik l hl)) ji li
    have t := b'.meet j l i hj hl (ii i h)
    apply Subset.trans _ (union_subset s t)
    intro d hd
    simp only [F,first,front,traces,link,mem_inter,mem_union] at hd ⊢
    grind
  refine ⟨⟨I,b'.J,b'.K,E,z,hi,b'.hj,b'.hk,he,
    disjoint_left.mpr (fun j hj hl => jk j hj j (ik j hl) rfl),ce,
    subset_union_left,zc,ze,?_,?_,?_,?_,?_⟩⟩
  · intro i
    have t := cardOne hA hu hw out i
    rw [a.lines] at t
    omega
  · intro i j h no
    have ne : C i ≠ C j := fun e => no (inFibre.mpr (e.symm.trans (ii i h)))
    have d := cardTwo A u w p i j
    dsimp only at d
    have q := Nat.add_le_add (a.pencil i j (ri i h) ne) (b'.pencil i j (ii i h) (Ne.symm ne))
    rw [← d] at q
    have cp := commonPair i j
    unfold C at cp
    omega
  · intro j l i hj hl h
    exact (card_le_card (one j l i hj hl h)).trans (card_singleton _).le
  · intro j l i d hj hl h hd no
    have s := one j l i hj hl h
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht,hd'⟩ := mem_inter.mp ht
    obtain rfl' := mem_singleton.mp (s ht)
    apply miss d hd no
    rw [← rfl']
    have hu' : t ∈ col A u := (mem_inter.mp (mem_inter.mp ((rfl' : t = r).symm ▸
      (ri i h) : t ∈ C i)).1).1
    have hw' : t ∈ col A w := (mem_inter.mp (mem_inter.mp (rfl'.symm ▸ (ri i h) : t ∈ C i)).2).1
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hu',(mem_inter.mp hd').2⟩,
      mem_inter.mpr ⟨hw',(mem_inter.mp hd').2⟩⟩
  intro j hj
  have ne := jk j hj z zline
  have d := cardTwo A u w p j z
  dsimp only at d
  have q := Nat.add_le_add (a.pencil j z (rj j hj) ne) (b.pairs j z ne)
  rw [← d] at q
  have cp := commonPair j z
  unfold C at cp
  omega

def partners (A : Rows) (u w : Fin 33) := (cell A u w).erase w

theorem inPartners {z : Fin 33} : z ∈ partners A u w ↔
    z ≠ w ∧ z ≠ u ∧ link A u z = link A u w := by rw [partners,mem_erase,memCell]

theorem samePartners (hA : IsCovering 33 17 4 A) (hu : u ∈ low A) (hw : w ∈ low A)
    (ne : w ≠ u) : partners A u w = partners A w u := by
  have aux (x y : Fin 33) (hx : x ∈ low A) (hy : y ∈ low A) (h : y ≠ x) :
      partners A x y ⊆ partners A y x := by
    intro z hz
    obtain ⟨zy,zx,e⟩ := inPartners.mp hz
    refine inPartners.mpr ⟨zx,zy,?_⟩
    have a := partner (by decide) (by decide) hA hx hy h zx zy e
    have t : link A y x ⊆ link A y z := by
      intro d hd
      obtain ⟨hd',hd⟩ := mem_inter.mp hd
      have q : d ∈ link A x y := mem_inter.mpr ⟨hd,hd'⟩
      exact mem_inter.mpr ⟨hd',(mem_inter.mp (a.symm ▸ q : d ∈ front A x y ∩ col A z)).2⟩
    exact (eq_of_subset_of_card_le t (by
      rw [seven (by decide) (by decide) hA hy zy,seven (by decide) (by decide) hA hy (Ne.symm h)])).symm
  exact Subset.antisymm (aux u w hu hw ne) (aux w u hw hu (Ne.symm ne))

/-- Each disjunct concerns a single link through u, marked at w. The common
    trace is just its restriction to the seven positions containing w.
    Neither disjunct specifies any private positions of the second link. -/
def Local (A : Rows) (u w : Fin 33) : Prop :=
  ((partners A u w).card < 3 ∧
    ∀ p : Fin 31 → Fin 33, Function.Injective p → (∀ i, p i ≠ u ∧ p i ≠ w) →
      Nonempty (Light (traces A u p) (common (traces A u p) (traces A w p)))) ∨
  ((partners A u w).card = 3 ∧
    ∀ p : Fin 28 → Fin 33, Function.Injective p → (∀ i, p i ≠ u ∧ p i ≠ w) →
      (∀ i, p i ∉ partners A u w) →
      Nonempty (Heavy (traces A u p) (common (traces A u p) (traces A w p)) (link A u w)))

def Profiles (A : Rows) : Prop := ∀ u ∈ low A, ∀ w ∈ low A, w ≠ u → Local A u w

theorem glue (hA : IsCovering 33 17 4 A) (h : Profiles A) : Marked A := by
  intro x hx y hy ne
  have a := h x hx y hy ne
  have b := h y hy x hx (Ne.symm ne)
  unfold Local at a b
  have eq := samePartners hA hx hy ne
  have le : link A y x = link A x y := inter_comm _ _
  rw [← eq,le] at b
  let O := univ \ ({y,x} : Finset (Fin 33))
  have no : O.card = 31 := by
    unfold O
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_pair_eq_two_iff.mpr ne]
  have out (z) (hz : z ∈ O) : z ≠ x ∧ z ≠ y := by
    simp only [O,mem_sdiff,mem_insert,mem_singleton] at hz
    grind
  rcases a with ⟨l,a⟩|⟨l,a⟩
  · rcases b with ⟨_,b⟩|⟨g,_⟩
    · let p := enumerate no
      have hp := inj no
      have f (i) : p i ≠ x ∧ p i ≠ y := out _ (inSet no i)
      obtain ⟨m⟩ := a p hp f
      obtain ⟨r⟩ := b p hp (fun i => (f i).symm)
      have d := r.bound
      rw [symm] at d
      exact Or.inl ⟨p,hp,matchSmall hA hx hy f m d⟩
    omega
  rcases b with ⟨g,_⟩|⟨_,b⟩
  · omega
  have sub : partners A x y ⊆ O := by
    intro z hz
    obtain ⟨zy,zx,_⟩ := inPartners.mp hz
    simp [O,zy,zx]
  have n : (O \ partners A x y).card = 28 := by
    rw [card_sdiff_of_subset sub,no,l]
  let p := enumerate n
  have hp := inj n
  have f (i) : p i ≠ x ∧ p i ≠ y := out _ (mem_sdiff.mp (inSet n i)).1
  have g (i) : p i ∉ partners A x y := (mem_sdiff.mp (inSet n i)).2
  obtain ⟨m⟩ := a p hp f g
  have r := b p hp (fun i => (f i).symm) g
  rw [symm] at r
  obtain ⟨r⟩ := r
  obtain ⟨pencil⟩ := matchFull hA hx hy f m r
  exact Or.inr ⟨⟨partners A x y,l,fun _ hz => (inPartners.mp hz).2.1,
    fun _ hz => (inPartners.mp hz).1,fun _ hz => (inPartners.mp hz).2.2,
    p,hp,g,pencil⟩⟩

theorem reduce17 (localForm : ∀ A : Rows, IsCovering 33 17 4 A → A.card = 29 → Profiles A)
    (classes : ∀ A : Rows, IsCovering 33 17 4 A → A.card ≤ 29 → Classified A 17) :
    LowerBound 33 17 4 30 := by
  intro A hA
  by_contra hn
  have h : A.card ≤ 29 := by omega
  have c := classes A hA h
  have b := (only17 (by decide) (by decide) hA h c).2.1
  exact finish17 hA h c (glue hA (localForm A hA b))

end LeapsInBounds.Proofs.QuadAlign
