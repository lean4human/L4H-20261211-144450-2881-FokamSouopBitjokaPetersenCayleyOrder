import Target
import PetersenUpperBound
import PetersenSmallAbelian
import PetersenHostEncoding
import PetersenSearchBridge
import PetersenSearchCertificates

open SimpleGraph

private theorem bool_conflict (b : Bool) (h₁ : b = true) (h₂ : b = false) : False :=
  Bool.noConfusion (h₁.symm.trans h₂)

private theorem no_small_cayley_host {G : Type} [Fintype G] [AddCommGroup G]
    (hhi : Fintype.card G < 16) (S : Set G) (f : PetersenVertex ↪ G)
    (hi : ∀ u v, (addCayley S).edist (f u) (f v) = petersenGraph.edist u v) : False := by
  have hcard : Fintype.card PetersenVertex = 10 := by
    rw [Fintype.card_finset_len]
    decide
  have hlo := Fintype.card_le_of_injective f f.injective
  rw [hcard] at hlo
  obtain hcyc | hprod := smallAbelian_normal_form G hlo hhi
  · obtain ⟨e⟩ := hcyc
    let n := Fintype.card G
    have : NeZero n := ⟨by dsimp [n]; omega⟩
    let e' : G ≃+ ZMod n × ZMod 1 := e.trans AddEquiv.prodUnique.symm
    obtain ⟨g, hg, h0⟩ := cayley_host_feasible n 1 e' S f hi
    have h := feasible_mask_search n 1 g hg h0
    have hnlo : 10 ≤ n := hlo
    have hnhi : n < 16 := hhi
    have hn : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
    have cert : ∀ m : ℕ, m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 →
        maskSearch m 1 9 [0] 0 0 = false := by
      intro m hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · exact no_host10
      · exact no_host11
      · exact no_host12
      · exact no_host13
      · exact no_host14
      · exact no_host15
    exact bool_conflict _ h (cert n hn)
  · obtain ⟨e⟩ := hprod
    obtain ⟨g, hg, h0⟩ := cayley_host_feasible 6 2 e S f hi
    have h := feasible_mask_search 6 2 g hg h0
    exact bool_conflict _ h no_host6x2

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨clebsch_host, ?_⟩
  intro n hn
  by_contra h
  obtain ⟨G, fG, hG, hcard, k⟩ := hn
  let _ : Fintype G := fG
  let _ : AddCommGroup G := hG
  obtain ⟨S, f, hi⟩ := k
  exact no_small_cayley_host (by simpa [hcard] using lt_of_not_ge h) S f hi
