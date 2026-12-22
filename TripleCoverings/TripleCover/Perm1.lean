module
public import TripleCover.Branch
@[expose] public section
namespace TripleCover.Search
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem perm1_0 : Legal 1 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide +kernel
theorem perm1_1 : Legal 1 [0, 4, 2, 3, 1, 5, 6, 7, 8, 9, 10, 11, 12] := by decide +kernel
theorem perm1_2 : Legal 1 [0, 1, 5, 3, 4, 2, 6, 7, 8, 9, 10, 11, 12] := by decide +kernel
theorem perm1_3 : Legal 1 [0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11, 12] := by decide +kernel
theorem perm1_4 : Legal 1 [0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11, 12] := by decide +kernel
theorem perm1_5 : Legal 1 [0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 12] := by decide +kernel
theorem perm1_7 : Legal 1 [0, 4, 2, 6, 1, 5, 3, 7, 8, 9, 10, 11, 12] := by decide +kernel
theorem perm1_8 : Legal 1 [0, 4, 3, 2, 1, 6, 5, 8, 7, 9, 10, 11, 12] := by decide +kernel
theorem perm1_9 : Legal 1 [0, 2, 4, 3, 5, 1, 6, 7, 9, 8, 10, 11, 12] := by decide +kernel
theorem perm1_10 : Legal 1 [0, 1, 5, 6, 4, 2, 3, 7, 8, 9, 10, 11, 12] := by decide +kernel
theorem perm1_11 : Legal 1 [0, 1, 3, 5, 4, 6, 2, 8, 7, 9, 10, 11, 12] := by decide +kernel
theorem perm1_13 : Legal 1 [0, 1, 6, 2, 4, 3, 5, 8, 7, 9, 10, 11, 12] := by decide +kernel
theorem perm1_14 : Legal 1 [0, 2, 1, 6, 5, 4, 3, 7, 9, 8, 10, 11, 12] := by decide +kernel
theorem perm1_15 : Legal 1 [0, 3, 1, 2, 6, 4, 5, 8, 9, 7, 10, 11, 12] := by decide +kernel
theorem perm1_16 : Legal 1 [0, 2, 3, 1, 5, 6, 4, 9, 7, 8, 10, 11, 12] := by decide +kernel
theorem perm1_17 : Legal 1 [0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11, 12] := by decide +kernel
theorem perm1_18 : Legal 1 [0, 4, 3, 5, 1, 6, 2, 8, 7, 9, 10, 11, 12] := by decide +kernel
theorem perm1_20 : Legal 1 [0, 4, 6, 2, 1, 3, 5, 8, 7, 9, 10, 11, 12] := by decide +kernel
theorem perm1_21 : Legal 1 [0, 2, 4, 6, 5, 1, 3, 7, 9, 8, 10, 11, 12] := by decide +kernel
theorem perm1_22 : Legal 1 [0, 3, 4, 2, 6, 1, 5, 8, 9, 7, 10, 11, 12] := by decide +kernel
theorem perm1_23 : Legal 1 [0, 2, 3, 4, 5, 6, 1, 9, 7, 8, 10, 11, 12] := by decide +kernel
theorem perm1_24 : Legal 1 [0, 1, 6, 5, 4, 3, 2, 8, 7, 9, 10, 11, 12] := by decide +kernel
theorem perm1_26 : Legal 1 [0, 3, 1, 5, 6, 4, 2, 8, 9, 7, 10, 11, 12] := by decide +kernel
theorem perm1_28 : Legal 1 [0, 6, 1, 2, 3, 4, 5, 8, 9, 7, 10, 11, 12] := by decide +kernel
theorem perm1_29 : Legal 1 [0, 2, 6, 1, 5, 3, 4, 9, 7, 8, 10, 11, 12] := by decide +kernel
theorem perm1_30 : Legal 1 [0, 3, 2, 1, 6, 5, 4, 9, 8, 7, 10, 11, 12] := by decide +kernel
theorem perm1_31 : Legal 1 [0, 4, 6, 5, 1, 3, 2, 8, 7, 9, 10, 11, 12] := by decide +kernel
theorem perm1_33 : Legal 1 [0, 3, 4, 5, 6, 1, 2, 8, 9, 7, 10, 11, 12] := by decide +kernel
theorem perm1_36 : Legal 1 [0, 2, 6, 4, 5, 3, 1, 9, 7, 8, 10, 11, 12] := by decide +kernel
theorem perm1_40 : Legal 1 [0, 3, 5, 1, 6, 2, 4, 9, 8, 7, 10, 11, 12] := by decide +kernel
end TripleCover.Search
