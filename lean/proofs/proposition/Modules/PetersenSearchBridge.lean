import PetersenBitSearch

theorem feasible_mask_search (a b : ℕ) (f : ℕ → ℕ)
    (hf : feasibleLabels a b f) (h0 : f 0 = 0) :
    maskSearch a b 9 [0] 0 0 = true := by
  have hsearch : searchHost a b 9 [0] [] = true := by
    have hs := search_complete a b f hf 9 1 (by decide) [] (by intro r hr; simp at hr)
    have hunfold : searchHost a b 9 ([f 0]) [] = true := hs
    simpa [h0] using hunfold
  exact maskSearch_of_searchHost a b 9 [0] [] (by simp) hsearch
