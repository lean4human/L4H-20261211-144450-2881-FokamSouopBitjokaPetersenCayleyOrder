import PetersenSearchCore

theorem maskSearch_from_children (a b fuel : ℕ)
    (hchildren : ∀ x, x < a * b → x ≠ 0 →
      maskSearch a b fuel [0, x] (2 ^ hostDifference a b x 0) 0 = false) :
    maskSearch a b (fuel + 1) [0] 0 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [maskSearch] at h
  simp only [List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨x, hx, hfree, _, hrec⟩ := h
  have hne : x ≠ 0 := by simpa using hfree
  have hterm : newPairs a b x [0] = [(hostDifference a b x 0, true)] := by
    rfl
  have he : maskSearch a b fuel [0, x] (2 ^ hostDifference a b x 0) 0 = true := by
    rw [hterm] at hrec
    simpa [bitsOf] using hrec
  rw [hchildren _ (List.mem_range.mp hx) hne] at he
  contradiction
