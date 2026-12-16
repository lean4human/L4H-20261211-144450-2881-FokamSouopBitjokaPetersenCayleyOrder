import Mathlib

open Finset DirectSum

theorem smallAbelian_factors (G : Type) [AddCommGroup G] [Fintype G]
    (hsmall : Fintype.card G < 16) :
    ∃ (m : ℕ) (n : Fin m → ℕ), m ≤ 3 ∧ (∀ i, 2 ≤ n i) ∧
      (∏ i, n i) = Fintype.card G ∧ Nonempty (G ≃+ ∀ i, ZMod (n i)) := by
  classical
  obtain ⟨ι, fι, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let k := Fintype.card ι
  let index := Fintype.equivFin ι
  let sizes (j : Fin k) := n (index.symm j)
  have chooseNz (j : Fin k) : NeZero (sizes j) := ⟨by
    have hj := hn (index.symm j)
    exact Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hj)⟩
  let : ∀ j, NeZero (sizes j) := chooseNz
  let perm : (∀ i, ZMod (n i)) ≃+ (∀ j, ZMod (sizes j)) :=
    { Equiv.piCongrLeft' (fun i => ZMod (n i)) index with
      map_add' := fun _ _ => rfl }
  let equiv := e.trans ((DirectSum.addEquivProd _).trans perm)
  have hcard : (∏ j, sizes j) = Fintype.card G := by
    have he := Fintype.card_congr equiv.toEquiv
    simpa only [Fintype.card_pi, ZMod.card] using he.symm
  have hx : 2 ^ k ≤ ∏ j, sizes j := by
    have hl : (∏ _ : Fin k, 2) ≤ ∏ j, sizes j :=
      prod_le_prod (fun j _ => hn (index.symm j))
    simpa using hl
  have hk : k ≤ 3 := by
    by_contra h
    have hm : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hcard] at hx
    norm_num at hm
    omega
  exact ⟨k, sizes, hk, fun j => hn (index.symm j), hcard, ⟨equiv⟩⟩

private def piTwoAdd (n : Fin 2 → ℕ) :
    (∀ i, ZMod (n i)) ≃+ ZMod (n 0) × ZMod (n 1) :=
  { piFinTwoEquiv (fun i => ZMod (n i)) with map_add' := fun _ _ => rfl }

private def piThreeAdd (n : Fin 3 → ℕ) :
    (∀ i, ZMod (n i)) ≃+ ZMod (n 0) × (ZMod (n 1) × ZMod (n 2)) :=
  { (Fin.consEquiv (fun i => ZMod (n i))).symm.trans
      ((Equiv.refl _).prodCongr (piFinTwoEquiv (fun i => ZMod (n i.succ)))) with
    map_add' := fun _ _ => rfl }

private theorem twoFactors (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hlo : 10 ≤ a * b) (hhi : a * b < 16) :
    a.Coprime b ∨ (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 2) := by
  have hA := Nat.mul_le_mul_left a hb
  have hB := Nat.mul_le_mul_right b ha
  have ha' : a ≤ 7 := by omega
  have hb' : b ≤ 7 := by omega
  interval_cases a <;> interval_cases b <;> first | contradiction | decide

private theorem threeFactors (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hlo : 10 ≤ a * b * c) (hhi : a * b * c < 16) :
    (a = 3 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 2) ∨
      (a = 2 ∧ b = 2 ∧ c = 3) := by
  have ha' : a ≤ 3 := by
    have h : a * (2 * 2) ≤ a * b * c :=
      (Nat.mul_le_mul_left a (Nat.mul_le_mul hb hc)).trans_eq (Nat.mul_assoc a b c).symm
    omega
  have hb' : b ≤ 3 := by
    have h : b * (2 * 2) ≤ a * b * c := calc
      _ ≤ b * (a * c) := Nat.mul_le_mul_left b (Nat.mul_le_mul ha hc)
      _ = _ := by ac_rfl
    omega
  have hc' : c ≤ 3 := by
    have h := Nat.mul_le_mul_right c (Nat.mul_le_mul ha hb)
    omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first | contradiction | decide

theorem smallAbelian_normal_form (G : Type) [AddCommGroup G] [Fintype G]
    (hlo : 10 ≤ Fintype.card G) (hhi : Fintype.card G < 16) :
    Nonempty (G ≃+ ZMod (Fintype.card G)) ∨ Nonempty (G ≃+ ZMod 6 × ZMod 2) := by
  obtain ⟨m, n, hm, hn, hc, ⟨e⟩⟩ := smallAbelian_factors G hhi
  interval_cases m
  · simp at hc
    omega
  · left
    have h : n 0 = Fintype.card G := by simpa using hc
    exact ⟨e.trans (AddEquiv.piUnique (fun i => ZMod (n i))) |>.trans (ZMod.ringEquivCongr h).toAddEquiv⟩
  · rw [Fin.prod_univ_two] at hc
    have e' := e.trans (piTwoAdd n)
    rcases twoFactors (n 0) (n 1) (hn 0) (hn 1) (hc ▸ hlo) (hc ▸ hhi) with he | ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact Or.inl ⟨e'.trans ((ZMod.chineseRemainder he).symm.toAddEquiv.trans
        (ZMod.ringEquivCongr hc).toAddEquiv)⟩
    · exact Or.inr ⟨e'.trans ((ZMod.ringEquivCongr h0).toAddEquiv.prodCongr
        (ZMod.ringEquivCongr h1).toAddEquiv) |>.trans AddEquiv.prodComm⟩
    · exact Or.inr ⟨e'.trans ((ZMod.ringEquivCongr h0).toAddEquiv.prodCongr
        (ZMod.ringEquivCongr h1).toAddEquiv)⟩
  · rw [Fin.prod_univ_three] at hc
    have e' := e.trans (piThreeAdd n)
    right
    have combine : ZMod 3 × ZMod 2 ≃+ ZMod 6 := (ZMod.chineseRemainder (by decide : Nat.Coprime 3 2)).symm.toAddEquiv
    rcases threeFactors _ _ _ (hn 0) (hn 1) (hn 2) (hc ▸ hlo) (hc ▸ hhi) with
      ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
    · let ep := e'.trans ((ZMod.ringEquivCongr h0).toAddEquiv.prodCongr
        ((ZMod.ringEquivCongr h1).toAddEquiv.prodCongr (ZMod.ringEquivCongr h2).toAddEquiv))
      exact ⟨ep.trans (AddEquiv.prodAssoc.symm.trans (combine.prodCongr (AddEquiv.refl _)))⟩
    · let ep := e'.trans ((ZMod.ringEquivCongr h0).toAddEquiv.prodCongr
        ((ZMod.ringEquivCongr h1).toAddEquiv.prodCongr (ZMod.ringEquivCongr h2).toAddEquiv))
      exact ⟨ep.trans ((AddEquiv.refl _).prodCongr combine) |>.trans AddEquiv.prodComm⟩
    · let ep := e'.trans ((ZMod.ringEquivCongr h0).toAddEquiv.prodCongr
        ((ZMod.ringEquivCongr h1).toAddEquiv.prodCongr (ZMod.ringEquivCongr h2).toAddEquiv))
      exact ⟨ep.trans ((AddEquiv.refl _).prodCongr (AddEquiv.prodComm.trans combine)) |>.trans
        AddEquiv.prodComm⟩
