import PetersenSearchBranch

private theorem branch_1 :
    maskSearch 6 2 8 [0, 1] (2 ^ hostDifference 6 2 1 0) 0 = false := by
  decide +kernel

private theorem branch_2 :
    maskSearch 6 2 8 [0, 2] (2 ^ hostDifference 6 2 2 0) 0 = false := by
  decide +kernel

private theorem branch_3 :
    maskSearch 6 2 8 [0, 3] (2 ^ hostDifference 6 2 3 0) 0 = false := by
  decide +kernel

private theorem branch_4 :
    maskSearch 6 2 8 [0, 4] (2 ^ hostDifference 6 2 4 0) 0 = false := by
  decide +kernel

private theorem branch_5 :
    maskSearch 6 2 8 [0, 5] (2 ^ hostDifference 6 2 5 0) 0 = false := by
  decide +kernel

private theorem branch_6 :
    maskSearch 6 2 8 [0, 6] (2 ^ hostDifference 6 2 6 0) 0 = false := by
  decide +kernel

private theorem branch_7 :
    maskSearch 6 2 8 [0, 7] (2 ^ hostDifference 6 2 7 0) 0 = false := by
  decide +kernel

private theorem branch_8 :
    maskSearch 6 2 8 [0, 8] (2 ^ hostDifference 6 2 8 0) 0 = false := by
  decide +kernel

private theorem branch_9 :
    maskSearch 6 2 8 [0, 9] (2 ^ hostDifference 6 2 9 0) 0 = false := by
  decide +kernel

private theorem branch_10 :
    maskSearch 6 2 8 [0, 10] (2 ^ hostDifference 6 2 10 0) 0 = false := by
  decide +kernel

private theorem branch_11 :
    maskSearch 6 2 8 [0, 11] (2 ^ hostDifference 6 2 11 0) 0 = false := by
  decide +kernel

theorem no_host6x2 : maskSearch 6 2 9 [0] 0 0 = false := by
  apply maskSearch_from_children 6 2 8
  intro x hx h0
  have cases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
