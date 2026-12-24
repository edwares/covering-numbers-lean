module
public import TripleCover.Branch
@[expose] public section
namespace TripleCover.Search
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem perm2_0 : Legal 2 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide +kernel
theorem perm2_1 : Legal 2 [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide +kernel
theorem perm2_2 : Legal 2 [0, 1, 2, 3, 4, 8, 6, 7, 5, 9, 10, 11, 12] := by decide +kernel
theorem perm2_3 : Legal 2 [0, 1, 2, 3, 4, 5, 9, 7, 8, 6, 10, 11, 12] := by decide +kernel
theorem perm2_4 : Legal 2 [0, 1, 2, 3, 4, 5, 6, 10, 8, 9, 7, 11, 12] := by decide +kernel
theorem perm2_5 : Legal 2 [0, 1, 2, 4, 3, 6, 5, 7, 9, 8, 10, 11, 12] := by decide +kernel
theorem perm2_6 : Legal 2 [0, 1, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11, 12] := by decide +kernel
theorem perm2_8 : Legal 2 [1, 0, 2, 3, 4, 5, 9, 7, 8, 6, 10, 11, 12] := by decide +kernel
theorem perm2_9 : Legal 2 [1, 0, 2, 3, 4, 5, 6, 10, 8, 9, 7, 11, 12] := by decide +kernel
theorem perm2_10 : Legal 2 [1, 0, 2, 4, 3, 6, 5, 7, 9, 8, 10, 11, 12] := by decide +kernel
theorem perm2_11 : Legal 2 [1, 0, 3, 2, 4, 5, 7, 6, 8, 10, 9, 11, 12] := by decide +kernel
theorem perm2_14 : Legal 2 [0, 1, 2, 4, 3, 6, 8, 7, 9, 5, 10, 11, 12] := by decide +kernel
theorem perm2_15 : Legal 2 [0, 1, 3, 2, 4, 8, 7, 6, 5, 10, 9, 11, 12] := by decide +kernel
theorem perm2_16 : Legal 2 [0, 1, 2, 3, 4, 5, 9, 10, 8, 6, 7, 11, 12] := by decide +kernel
theorem perm2_17 : Legal 2 [0, 1, 2, 4, 3, 9, 5, 7, 6, 8, 10, 11, 12] := by decide +kernel
theorem perm2_19 : Legal 2 [0, 1, 2, 4, 3, 6, 5, 10, 9, 8, 7, 11, 12] := by decide +kernel
theorem perm2_21 : Legal 2 [0, 1, 4, 2, 3, 6, 7, 5, 9, 10, 8, 11, 12] := by decide +kernel
theorem perm2_22 : Legal 2 [0, 1, 3, 4, 2, 7, 5, 6, 10, 8, 9, 11, 12] := by decide +kernel
theorem perm2_26 : Legal 2 [1, 0, 3, 2, 4, 8, 7, 6, 5, 10, 9, 11, 12] := by decide +kernel
theorem perm2_28 : Legal 2 [1, 0, 2, 4, 3, 9, 5, 7, 6, 8, 10, 11, 12] := by decide +kernel
theorem perm2_30 : Legal 2 [1, 0, 2, 4, 3, 6, 5, 10, 9, 8, 7, 11, 12] := by decide +kernel
theorem perm2_33 : Legal 2 [1, 0, 3, 4, 2, 7, 5, 6, 10, 8, 9, 11, 12] := by decide +kernel
theorem perm2_35 : Legal 2 [0, 1, 2, 4, 3, 9, 8, 7, 6, 5, 10, 11, 12] := by decide +kernel
theorem perm2_43 : Legal 2 [0, 1, 4, 2, 3, 9, 7, 5, 6, 10, 8, 11, 12] := by decide +kernel
theorem perm2_44 : Legal 2 [0, 1, 3, 4, 2, 7, 5, 9, 10, 8, 6, 11, 12] := by decide +kernel
theorem perm2_46 : Legal 2 [0, 1, 3, 4, 2, 10, 5, 6, 7, 8, 9, 11, 12] := by decide +kernel
theorem perm2_49 : Legal 2 [1, 0, 2, 4, 3, 9, 8, 7, 6, 5, 10, 11, 12] := by decide +kernel
theorem perm2_53 : Legal 2 [1, 0, 4, 2, 3, 6, 7, 8, 9, 10, 5, 11, 12] := by decide +kernel
theorem perm2_57 : Legal 2 [1, 0, 4, 2, 3, 9, 7, 5, 6, 10, 8, 11, 12] := by decide +kernel
theorem perm2_62 : Legal 2 [0, 1, 2, 4, 3, 9, 8, 10, 6, 5, 7, 11, 12] := by decide +kernel
theorem perm2_63 : Legal 2 [0, 1, 3, 2, 4, 8, 10, 9, 5, 7, 6, 11, 12] := by decide +kernel
theorem perm2_67 : Legal 2 [0, 1, 3, 4, 2, 10, 8, 6, 7, 5, 9, 11, 12] := by decide +kernel
theorem perm2_69 : Legal 2 [0, 1, 4, 2, 3, 9, 10, 5, 6, 7, 8, 11, 12] := by decide +kernel
theorem perm2_70 : Legal 2 [0, 1, 3, 4, 2, 10, 5, 9, 7, 8, 6, 11, 12] := by decide +kernel
theorem perm2_72 : Legal 2 [0, 1, 4, 3, 2, 10, 6, 5, 7, 9, 8, 11, 12] := by decide +kernel
theorem perm2_82 : Legal 2 [1, 0, 4, 3, 2, 7, 9, 5, 10, 6, 8, 11, 12] := by decide +kernel
theorem perm2_83 : Legal 2 [1, 0, 4, 3, 2, 10, 6, 5, 7, 9, 8, 11, 12] := by decide +kernel
theorem perm2_88 : Legal 2 [0, 1, 4, 3, 2, 10, 9, 5, 7, 6, 8, 11, 12] := by decide +kernel
theorem perm2_93 : Legal 2 [1, 0, 4, 3, 2, 10, 9, 5, 7, 6, 8, 11, 12] := by decide +kernel
theorem perm2_94 : Legal 2 [0, 1, 4, 3, 2, 10, 9, 8, 7, 6, 5, 11, 12] := by decide +kernel
theorem perm2_95 : Legal 2 [1, 0, 4, 3, 2, 10, 9, 8, 7, 6, 5, 11, 12] := by decide +kernel
end TripleCover.Search
