import PetersenSearchBranch

private theorem branch_1 :
    maskSearch 15 1 8 [0, 1] (2 ^ hostDifference 15 1 1 0) 0 = false := by
  decide +kernel

private theorem branch_2 :
    maskSearch 15 1 8 [0, 2] (2 ^ hostDifference 15 1 2 0) 0 = false := by
  decide +kernel

private theorem branch_3 :
    maskSearch 15 1 8 [0, 3] (2 ^ hostDifference 15 1 3 0) 0 = false := by
  decide +kernel

private theorem branch_4 :
    maskSearch 15 1 8 [0, 4] (2 ^ hostDifference 15 1 4 0) 0 = false := by
  decide +kernel

private theorem branch_5 :
    maskSearch 15 1 8 [0, 5] (2 ^ hostDifference 15 1 5 0) 0 = false := by
  decide +kernel

private theorem branch_6 :
    maskSearch 15 1 8 [0, 6] (2 ^ hostDifference 15 1 6 0) 0 = false := by
  decide +kernel

private theorem branch_7 :
    maskSearch 15 1 8 [0, 7] (2 ^ hostDifference 15 1 7 0) 0 = false := by
  decide +kernel

private theorem branch_8 :
    maskSearch 15 1 8 [0, 8] (2 ^ hostDifference 15 1 8 0) 0 = false := by
  decide +kernel

private theorem branch_9 :
    maskSearch 15 1 8 [0, 9] (2 ^ hostDifference 15 1 9 0) 0 = false := by
  decide +kernel

private theorem branch_10 :
    maskSearch 15 1 8 [0, 10] (2 ^ hostDifference 15 1 10 0) 0 = false := by
  decide +kernel

private theorem branch_11 :
    maskSearch 15 1 8 [0, 11] (2 ^ hostDifference 15 1 11 0) 0 = false := by
  decide +kernel

private theorem branch_12 :
    maskSearch 15 1 8 [0, 12] (2 ^ hostDifference 15 1 12 0) 0 = false := by
  decide +kernel

private theorem branch_13 :
    maskSearch 15 1 8 [0, 13] (2 ^ hostDifference 15 1 13 0) 0 = false := by
  decide +kernel

private theorem branch_14 :
    maskSearch 15 1 8 [0, 14] (2 ^ hostDifference 15 1 14 0) 0 = false := by
  decide +kernel

theorem no_host15 : maskSearch 15 1 9 [0] 0 0 = false := by
  apply maskSearch_from_children 15 1 8
  intro x hx h0
  have cases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact branch_1
  · exact branch_2
  · exact branch_3
  · exact branch_4
  · exact branch_5
  · exact branch_6
  · exact branch_7
  · exact branch_8
  · exact branch_9
  · exact branch_10
  · exact branch_11
  · exact branch_12
  · exact branch_13
  · exact branch_14
