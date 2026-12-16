import PetersenFiniteSearch

private theorem bitsOf_test (kind : Bool) (pairs : List (ℕ × Bool)) (d : ℕ) :
    (bitsOf kind pairs).testBit d = true ↔ (d, kind) ∈ pairs := by
  induction pairs with
  | nil => simp [bitsOf]
  | cons p ps ih =>
    rcases p with ⟨u, v⟩
    by_cases hv : v = kind
    · subst v
      simp [bitsOf, Nat.testBit_or, Nat.testBit_two_pow, ih]
      exact or_congr eq_comm Iff.rfl
    · simp [bitsOf, hv, ih, Ne.symm hv]

private theorem bitsOf_append (kind : Bool) (xs ys : List (ℕ × Bool)) :
    bitsOf kind (xs ++ ys) = bitsOf kind xs ||| bitsOf kind ys := by
  induction xs with
  | nil => simp [bitsOf]
  | cons x xs ih =>
    rcases x with ⟨u, v⟩
    simp only [List.cons_append,bitsOf,ih,Nat.or_assoc]

private theorem bitsOf_disjoint (pairs : List (ℕ × Bool))
    (h : ∀ d, (d, true) ∈ pairs → (d, false) ∉ pairs) :
    bitsOf true pairs &&& bitsOf false pairs = 0 := by
  apply Nat.eq_of_testBit_eq
  intro d
  simp only [Nat.testBit_and, Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro he
  simp only [Bool.and_eq_true] at he
  obtain ⟨hy, hn⟩ := he
  exact h d ((bitsOf_test true pairs d).mp hy) ((bitsOf_test false pairs d).mp hn)

private theorem pairs_extend_disjoint (old new : List (ℕ × Bool))
    (hold : ∀ d, (d, true) ∈ old → (d, false) ∉ old)
    (hnew : ∀ r ∈ new, ∀ s ∈ old ++ new, pairConsistent r s = true) :
    ∀ d, (d, true) ∈ old ++ new → (d, false) ∉ old ++ new := by
  intro d ht hf
  rcases List.mem_append.mp ht with ht' | ht'
  · rcases List.mem_append.mp hf with hf' | hf'
    · exact hold d ht' hf'
    · simpa [pairConsistent] using hnew (d, false) hf' (d, true) ht
  · simpa [pairConsistent] using hnew (d, true) ht' (d, false) hf

theorem maskSearch_of_searchHost (a b fuel : ℕ) (xs : List ℕ)
    (pairs : List (ℕ × Bool)) (hp : ∀ d, (d, true) ∈ pairs → (d, false) ∉ pairs) :
    searchHost a b fuel xs pairs = true →
      maskSearch a b fuel xs (bitsOf true pairs) (bitsOf false pairs) = true := by
  induction fuel generalizing xs pairs with
  | zero => simp [maskSearch]
  | succ fuel ih =>
    simp only [searchHost, maskSearch, List.any_eq_true, Bool.and_eq_true, List.all_eq_true]
    rintro ⟨x, hx, hfree, hnew, hrec⟩
    have hp' := pairs_extend_disjoint pairs (newPairs a b x xs) hp hnew
    refine ⟨x, hx, hfree, ?_, ?_⟩
    · rw [← bitsOf_append, ← bitsOf_append, bitsOf_disjoint _ hp']
      rfl
    · rw [← bitsOf_append, ← bitsOf_append]
      exact ih _ _ hp' hrec
