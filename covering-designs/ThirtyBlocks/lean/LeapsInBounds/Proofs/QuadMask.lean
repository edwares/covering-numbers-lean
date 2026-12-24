module
public import LeapsInBounds.Proofs.QuadOrbit
public import LeapsInBounds.Proofs.QuadPure
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Coordinates for the executable inequalities. -/
@[expose] public section
namespace LeapsInBounds.Proofs.QuadTable
open Finset QuadTrace QuadPure

variable {ι α : Type} [DecidableEq α] {S : Finset ι} {R : Finset α}
  {A : ι → Finset α} {x y : ι} {i t u : ℕ}

theorem bits : ((List.range 128).all fun t =>
    (pack (fun a => t &&& a != 0) == t) &&
    (axes.all fun a => t &&& a == 0 || t &&& a == a) &&
    (triples.contains t == (wt t == 3)) &&
    (big.contains t == decide (4 ≤ wt t))) = true := by decide +kernel

theorem unpack (ht : t < 128) : pack (fun a => t &&& a != 0) = t :=
  eq_of_beq (by have h := List.all_eq_true.mp bits t (List.mem_range.mpr ht)
                simp only [Bool.and_eq_true] at h
                exact h.1.1.1)

theorem bit (ht : t < 128) (hi : i ∈ axes) : t &&& i = 0 ∨ t &&& i = i := by
  have h := List.all_eq_true.mp bits t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at h
  simpa using List.all_eq_true.mp h.1.1.2 i hi

theorem isTriple (ht : t < 128) : t ∈ triples ↔ wt t = 3 := by
  have h := List.all_eq_true.mp bits t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at h
  rw [← List.contains_iff_mem,eq_of_beq h.1.2,beq_iff_eq]

theorem isBig (ht : t < 128) : t ∈ big ↔ 4 ≤ wt t := by
  have h := List.all_eq_true.mp bits t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at h
  rw [← List.contains_iff_mem,eq_of_beq h.2,decide_eq_true_eq]

theorem below (h : t ∈ triples) : t < 128 :=
  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
    (triples.all fun a => decide (a < 128)) = true) t h)

theorem packed (f : ℕ → Bool) : pack f < 128 ∧ ∀ i ∈ axes, (pack f &&& i != 0) = f i := by
  have aux : ∀ a b c d e g h : Bool,
      let n := (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
        (if d then 8 else 0) + (if e then 16 else 0) +
        (if g then 32 else 0) + (if h then 64 else 0)
      n < 128 ∧ (n &&& 1 != 0) = a ∧ (n &&& 2 != 0) = b ∧ (n &&& 4 != 0) = c ∧
        (n &&& 8 != 0) = d ∧ (n &&& 16 != 0) = e ∧ (n &&& 32 != 0) = g ∧
        (n &&& 64 != 0) = h := by decide +kernel
  obtain ⟨le,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := aux (f 1) (f 2) (f 4) (f 8) (f 16) (f 32) (f 64)
  refine ⟨le,?_⟩
  intro i hi
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  exact h₇

theorem unique (ht : t < 128) (hu : u < 128)
    (e : ∀ i ∈ axes, t &&& i ≠ 0 ↔ u &&& i ≠ 0) : t = u := by
  have eq (i) (hi : i ∈ axes) : (t &&& i != 0) = (u &&& i != 0) := by
    apply Bool.eq_iff_iff.mpr; simpa using e i hi
  refine (unpack ht).symm.trans (Eq.trans ?_ (unpack hu))
  unfold pack
  simp only [eq 1 (by decide),eq 2 (by decide),eq 4 (by decide),eq 8 (by decide),eq 16 (by decide),eq 32 (by decide),eq 64 (by decide)]

theorem andSub (ht : t < 128) (hu : u < 128) :
    u &&& t = t ↔ ∀ i ∈ axes, t &&& i ≠ 0 → u &&& i ≠ 0 := by
  constructor
  · intro eq i hi n z
    rw [← eq,Nat.and_comm u,Nat.and_assoc,z,Nat.and_zero] at n
    contradiction
  intro h
  apply unique (lt_of_le_of_lt Nat.and_le_left hu) ht
  intro i hi
  rw [Nat.and_assoc]
  rcases bit ht hi with z|e
  · simp [z]
  have := h i hi
  rw [e] at this ⊢
  have n : i ≠ 0 := by intro r; rw [r] at hi; revert hi; decide
  simp [this n,n]

def code (f : ℕ → α) (Y : Finset α) := pack fun i => decide (f i ∈ Y)
def read (f : ℕ → α) (t : ℕ) :=
  (axes.filter (fun i => t &&& i != 0)).toFinset.image f

variable {X Y Z : Finset α} {f : ℕ → α}

def Chart (X : Finset α) (f : ℕ → α) := axes.toFinset.image f = X

theorem chart (n : X.card = 7) : ∃ f, Chart X f := by
  classical
  have eq : axes.toFinset.card = X.card := by rw [n]; decide
  let e := equivOfCardEq eq
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card by omega)
  let f := fun i => if h : i ∈ axes.toFinset then (e ⟨i,h⟩).val else a
  refine ⟨f,?_⟩
  unfold Chart
  ext r
  rw [mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simp only [f,dite_eq_left hi]
    exact (e ⟨i,hi⟩).property
  intro h
  obtain ⟨⟨i,hi⟩,he⟩ := e.surjective ⟨r,h⟩
  exact ⟨i,hi,by simp only [f,dite_eq_left hi,he]⟩

theorem codeLt (f : ℕ → α) (Y : Finset α) : code f Y < 128 := (packed _).1

theorem codeBit (f : ℕ → α) (Y : Finset α) (hi : i ∈ axes) :
    code f Y &&& i ≠ 0 ↔ f i ∈ Y := by
  have h := (packed (fun j => decide (f j ∈ Y))).2 i hi
  simpa [code] using Bool.eq_iff_iff.mp h

theorem memRead : i ∈ (axes.filter (fun j => t &&& j != 0)).toFinset ↔
    i ∈ axes ∧ t &&& i ≠ 0 := by simp

theorem Chart.axis (h : Chart X f) (hi : i ∈ axes) : f i ∈ X :=
  h ▸ mem_image_of_mem _ (List.mem_toFinset.mpr hi)

theorem Chart.inj (h : Chart X f) (n : X.card = 7) :
    Set.InjOn f (axes.toFinset : Set ℕ) :=
  injOn_of_card_image_eq (by rw [show _ = X from h,n]; decide)

theorem Chart.len (h : Chart X f) (n : X.card = 7) (t) : (read f t).card = wt t := by
  unfold read
  rw [card_image_of_injOn, List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide))]
  · rfl
  exact (h.inj n).mono fun _ hi => List.mem_toFinset.mpr (memRead.mp hi).1

theorem Chart.decode (h : Chart X f) (Y) : read f (code f Y) = X ∩ Y := by
  ext r
  simp only [read,mem_image,memRead,mem_inter]
  constructor
  · rintro ⟨i,⟨hi,hit⟩,rfl⟩
    exact ⟨h.axis hi,(codeBit _ _ hi).mp hit⟩
  rintro ⟨hx,hy⟩
  unfold Chart at h
  rw [← h] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have a := List.mem_toFinset.mp hi
  exact ⟨i,⟨a,(codeBit _ _ a).mpr hy⟩,rfl⟩

theorem Chart.eq (h : Chart X f) (n : X.card = 7) (ht : t < 128) :
    code f Y = t ↔ X ∩ Y = read f t := by
  refine ⟨fun e => by rw [← e,h.decode],fun e => ?_⟩
  apply unique (codeLt _ _) ht
  intro i hi
  rw [codeBit _ _ hi]
  constructor
  · intro a
    have u : f i ∈ read f t := e ▸ mem_inter.mpr ⟨h.axis hi,a⟩
    obtain ⟨j,hj,r⟩ := mem_image.mp u
    obtain ⟨hj,b⟩ := memRead.mp hj
    have eq := h.inj n (List.mem_toFinset.mpr hj) (List.mem_toFinset.mpr hi) r
    exact eq ▸ b
  intro a
  have u : f i ∈ read f t := mem_image_of_mem _ (memRead.mpr ⟨hi,a⟩)
  rw [← e] at u
  exact (mem_inter.mp u).2

theorem contain (ht : t < 128) : code f Y &&& t = t ↔ read f t ⊆ Y := by
  rw [andSub ht (codeLt _ _)]
  constructor
  · intro a r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    obtain ⟨hi,b⟩ := memRead.mp hi
    exact (codeBit _ _ hi).mp (a i hi b)
  intro a i hi b
  exact (codeBit _ _ hi).mpr (a (mem_image_of_mem _ (memRead.mpr ⟨hi,b⟩)))

theorem Chart.full (h : Chart X f) : code f X = 127 := by
  apply unique (codeLt _ _) (by decide)
  intro i hi
  rw [codeBit _ _ hi]
  have yes := List.all_eq_true.mp (by decide : (axes.all fun i => 127 &&& i != 0) = true) i hi
  simpa [h.axis hi] using yes

theorem Chart.move (h : Chart X f) {p : Perm} (hp : p.valid = true) :
    Chart X (f ∘ p.get) ∧ ∀ Y, code (f ∘ p.get) Y = p.act (code f Y) := by
  have e : axes.toFinset.image p.get = axes.toFinset := by
    symm
    apply eq_of_subset_of_card_le _ card_image_le
    intro i hi
    obtain ⟨j,hj,a⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp i (List.mem_toFinset.mp hi))
    exact mem_image.mpr ⟨j,List.mem_toFinset.mpr hj,eq_of_beq a⟩
  constructor
  · unfold Chart
    rw [← image_image,e]
    exact h
  intro Y
  apply unique (codeLt _ _) (packed _).1
  intro i hi
  have u : p.get i ∈ axes := List.mem_toFinset.mp (e ▸
    (mem_image_of_mem p.get (List.mem_toFinset.mpr hi) : p.get i ∈ axes.toFinset.image p.get))
  have a := (packed (fun j => code f Y &&& p.get j != 0)).2 i hi
  rw [codeBit _ _ hi,Function.comp_apply,← codeBit f Y u]
  simpa [Perm.act] using (Bool.eq_iff_iff.mp a).symm

def Seen (S : Finset ι) (A : ι → Finset α) (f : ℕ → α) (l : List ℕ) :=
  ∀ t ∈ l, ∃ y ∈ S, code f (A y) = t

structure Context (S : Finset ι) (R : Finset α) (A : ι → Finset α) (x : ι)
    (f : ℕ → α) (r : Row) : Prop where
  b : Balanced S R A
  hx : x ∈ S
  hn : S.card ≤ 66
  c : Chart (A x) f
  ok : r.valid = true
  seen : Seen S A f r.ts
  complete (y : ι) : y ∈ S → (A x ∩ A y).card = 3 → code f (A y) ∈ r.ts

theorem meets (b : Balanced S R A) (hx : x ∈ S) (c : Chart (A x) f)
    (hy : y ∈ S) {l} (s : Seen S A f l) : fits l (code f (A y)) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨z,hz,rfl⟩ := s t ht
  obtain ⟨a,ha⟩ := b.triple x y z hx hy hz
  obtain ⟨ha,hz'⟩ := mem_inter.mp ha
  obtain ⟨ha,hy'⟩ := mem_inter.mp ha
  unfold Chart at c
  rw [← c] at ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have i' := List.mem_toFinset.mp hi
  have ni := (codeBit _ _ i').mpr hy'
  have nj := (codeBit _ _ i').mpr hz'
  simp only [bne_iff_ne]
  intro h
  have u := congrArg (fun w : ℕ => w &&& i) h
  rw [Nat.and_assoc,(bit (codeLt f (A z)) i').resolve_left nj,Nat.zero_and] at u
  exact ni u

theorem viaRows (tree : Good []) (b : Balanced S R A) (hn : S.card ≤ 66) (hx : x ∈ S)
    (finish : ∀ f r, Context S R A x f r → Test S A x) : Test S A x := by
  by_contra neg
  let P := fun l => ∃ f, Chart (A x) f ∧ Seen S A f l
  apply tree P
  · rintro r ok ⟨f,c,s⟩
    by_cases h : ∀ y ∈ S, (A x ∩ A y).card = 3 → code f (A y) ∈ r.ts
    · exact False.elim (neg (finish f r ⟨b,hx,hn,c,ok,s,h⟩))
    simp only [not_forall] at h
    obtain ⟨y,hy,n,ne⟩ := h
    have g : wt (code f (A y)) = 3 := by rw [← c.len (b.len x hx),c.decode,n]
    refine ⟨_,(isTriple (codeLt _ _)).mpr g,?_,f,c,?_⟩
    · simp [more,ne,meets b hx c hy s]
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact ⟨y,hy,rfl⟩
    exact s t h
  · rintro p u v h ⟨f,c,s⟩
    obtain ⟨hp,sub⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨c',eq⟩ := c.move hp
    refine ⟨_,c',?_⟩
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp
      (List.contains_iff_mem.mp (List.all_eq_true.mp sub t ht))
    obtain ⟨y,hy,e⟩ := s i hi
    exact ⟨y,hy,by rw [eq,e]⟩
  obtain ⟨f,hf⟩ := chart (b.len x hx)
  exact ⟨_,hf,fun _ h => False.elim (List.not_mem_nil h)⟩

end LeapsInBounds.Proofs.QuadTable
