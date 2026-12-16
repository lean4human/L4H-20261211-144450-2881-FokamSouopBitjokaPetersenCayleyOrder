import PetersenSearchBranch

private theorem branch_1 :
    maskSearch 11 1 8 [0, 1] (2 ^ hostDifference 11 1 1 0) 0 = false := by
  decide +kernel

private theorem branch_2 :
    maskSearch 11 1 8 [0, 2] (2 ^ hostDifference 11 1 2 0) 0 = false := by
  decide +kernel

private theorem branch_3 :
    maskSearch 11 1 8 [0, 3] (2 ^ hostDifference 11 1 3 0) 0 = false := by
  decide +kernel

private theorem branch_4 :
    maskSearch 11 1 8 [0, 4] (2 ^ hostDifference 11 1 4 0) 0 = false := by
  decide +kernel

private theorem branch_5 :
    maskSearch 11 1 8 [0, 5] (2 ^ hostDifference 11 1 5 0) 0 = false := by
  decide +kernel

private theorem branch_6 :
    maskSearch 11 1 8 [0, 6] (2 ^ hostDifference 11 1 6 0) 0 = false := by
  decide +kernel

private theorem branch_7 :
    maskSearch 11 1 8 [0, 7] (2 ^ hostDifference 11 1 7 0) 0 = false := by
  decide +kernel

private theorem branch_8 :
    maskSearch 11 1 8 [0, 8] (2 ^ hostDifference 11 1 8 0) 0 = false := by
  decide +kernel

private theorem branch_9 :
    maskSearch 11 1 8 [0, 9] (2 ^ hostDifference 11 1 9 0) 0 = false := by
  decide +kernel

private theorem branch_10 :
    maskSearch 11 1 8 [0, 10] (2 ^ hostDifference 11 1 10 0) 0 = false := by
  decide +kernel

theorem no_host11 : maskSearch 11 1 9 [0] 0 0 = false := by
  apply maskSearch_from_children 11 1 8
  intro x hx h0
  have cases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
