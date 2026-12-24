module

public import LeapsInBounds.Proofs.CoveringDesignTen.Census

/-!
# A decision tree for five four-sets

Branch on the first selected four-set covering a required pair, ruling
out earlier choices for that pair. After three choices a single 70 by 70
bit matrix represents every ordered completion. Each nonzero bit must
have a corresponding entry in the supplied list of leaves.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen
open Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 80000000

def flags {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => 2^(f x) ||| flags f xs

def cut (e i : Nat) := 2^70-1 ^^^ (get single e &&& (2^(i+1)-1))

def both (w : Nat) := repeatWord w 70 70 &&& spread w 70 70
def either (w : Nat) := repeatWord w 70 70 ||| spread w 70 70

def ordered := 0x200000000000000000c0000000000000000380000000000000000f00000000000000003e0000000000000000fc0000000000000003f8000000000000000ff0000000000000003fe000000000000000ffc000000000000003ff800000000000000fff000000000000003ffe00000000000000fffc00000000000003fff80000000000000ffff00000000000003fffe0000000000000ffffc0000000000003ffff8000000000000fffff0000000000003ffffe000000000000fffffc000000000003fffff800000000000ffffff000000000003fffffe00000000000ffffffc00000000003ffffff80000000000fffffff00000000003ffffffe0000000000fffffffc0000000003fffffff8000000000ffffffff0000000003fffffffe000000000ffffffffc000000003ffffffff800000000fffffffff000000003ffffffffe00000000fffffffffc00000003fffffffff80000000ffffffffff00000003fffffffffe0000000ffffffffffc0000003ffffffffff8000000fffffffffff0000003ffffffffffe000000fffffffffffc000003fffffffffff800000ffffffffffff000003fffffffffffe00000ffffffffffffc00003ffffffffffff80000fffffffffffff00003ffffffffffffe0000fffffffffffffc0003fffffffffffff8000ffffffffffffff0003fffffffffffffe000ffffffffffffffc003ffffffffffffff800fffffffffffffff003ffffffffffffffe00fffffffffffffffc03fffffffffffffff80ffffffffffffffff03fffffffffffffffe0ffffffffffffffffc3ffffffffffffffff8fffffffffffffffff3ffffffffffffffffe

def pairTests := single.map either

def moveTable := (List.range 19).map fun e =>
  (get options e).map fun i => (i, both (cut e i))

def keep (e i : Nat) := ((get moveTable e).lookup i).getD 0

def node {α : Type} (f : Nat → Nat → Nat → Nat → α → Bool)
    (m u v w : Nat) (l : Layer α) : Bool :=
  let e := m.log2
  m != 0 && (get single e &&& u == flags Prod.fst l) &&
    l.all fun z => f (m &&& get missing z.1) (u &&& cut e z.1)
      (v &&& keep e z.1) (70*w + z.1) z.2

def last (m _ v w : Nat) (l : Leaf) : Bool :=
  let a := screen pairTests m v
  let codes := flags (fun r => (r / 343000) % 4900) l
  (a &&& codes == a) &&
    l.all fun r => r % 70 * 4900 + (r / 70 % 70) * 70 + (r / 4900 % 70) == w

def start := node (node (node last)) 524287 (2^70-1) ordered 0 tree

def collect {α : Type} (f : α → List Nat) (l : Layer α) :=
  l.flatMap (fun z => f z.2)

def records := collect (collect (collect id)) tree
def first (r : Nat) := r % 70
def second (r : Nat) := r / 70 % 70
def third (r : Nat) := r / 4900 % 70
def fourth (r : Nat) := r / 343000 % 4900 / 70
def fifth (r : Nat) := r / 343000 % 70
def unpack (r : Nat) := [first r, second r, third r, fourth r, fifth r]
def number (r : Nat) := r / 1680700000 % 17
def perm (r : Nat) := r / 28571900000
def demand (r : Nat) :=
  get trio (first r) &&& get trio (second r) &&& get trio (third r) &&&
  get trio (fourth r) &&& get trio (fifth r)

theorem checked : start = true := by decide +kernel
theorem table_ok : records.map demand = candidates := by decide +kernel

end LeapsInBounds.Proofs.CoveringDesignTen
