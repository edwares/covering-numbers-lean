module

public import C1484
public import C1484.SevenCombine
public import C1484.SevenS1L0Done
public import C1484.SevenS2L0Done
public import C1484.SevenS2L6Done
public import C1484.SevenS2L8Done
public import C1484.SevenS3L0Done
public import C1484.SevenS3L3Done
public import C1484.SevenS3L5Done
public import C1484.SevenS3L6Done
public import C1484.SevenS3L7Done
public import C1484.SevenS4L0Done
public import C1484.SevenS4L3Done
public import C1484.SevenS4L5Done
public import C1484.SevenS5L0Done
public import C1484.SevenS5L3Done
public import C1484.SevenS6L0Done
public import C1484.SevenS7L0Done
public import C1484.SevenS7L2Done
public import C1484.SevenH1L0Done
public import C1484.SevenH2L0Done
public import C1484.SevenH2L6Done
public import C1484.SevenH2L8Done
public import C1484.SevenH3L0Done
public import C1484.SevenH3L3Done
public import C1484.SevenH3L5Done
public import C1484.SevenH3L6Done
public import C1484.SevenH3L7Done
public import C1484.SevenH4L0Done
public import C1484.SevenH4L3Done
public import C1484.SevenH4L5Done
public import C1484.SevenH5L0Done
public import C1484.SevenH5L3Done
public import C1484.SevenH6L0Done
public import C1484.SevenH7L0Done
public import C1484.SevenH7L2Done

@[expose] public section

/-! Final statement with an explicit construction and a universal lower bound. -/
open LeapsInBounds.CoveringDesign
open C1484.Seven C1484.Seven.Packed Finset
namespace C1484

theorem complete_blocking : ∀ k, Seven.PairBlocked k :=
  all_blocked
    (one_from_chains
      doneS1L0
      doneS2L0
      doneS2L6
      doneS2L8
      doneS3L0
      doneS3L3
      doneS3L5
      doneS3L6
      doneS3L7
      doneS4L0
      doneS4L3
      doneS4L5
      doneS5L0
      doneS5L3
      doneS6L0
      doneS7L0
      doneS7L2)
    (high_from_chains
      doneH1L0
      doneH2L0
      doneH2L6
      doneH2L8
      doneH3L0
      doneH3L3
      doneH3L5
      doneH3L6
      doneH3L7
      doneH4L0
      doneH4L3
      doneH4L5
      doneH5L0
      doneH5L3
      doneH6L0
      doneH7L0
      doneH7L2)

theorem lower24 : LowerBound 14 8 4 24 :=
  lower_of_blocked complete_blocking

theorem covering_14_8_4 :
    (∀ B : Design, IsCovering 14 8 4 B → 24 ≤ B.card) ∧
    (∃ B : Design, IsCovering 14 8 4 B ∧ B.card = 24) :=
  ⟨lower24, blocks, isCover, blockCount⟩

end C1484
