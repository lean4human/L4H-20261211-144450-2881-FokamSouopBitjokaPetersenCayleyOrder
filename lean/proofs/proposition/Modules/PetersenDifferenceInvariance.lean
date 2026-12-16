import PetersenUpperBound

open SimpleGraph

theorem petersen_cayley_adj {G : Type} [AddCommGroup G] (S : Set G)
    (f : PetersenVertex ↪ G)
    (hi : ∀ u v, (addCayley S).edist (f u) (f v) = petersenGraph.edist u v)
    (u v : PetersenVertex) :
    (addCayley S).Adj (f u) (f v) ↔ petersenGraph.Adj u v := by
  rw [← edist_eq_one_iff_adj, hi, edist_eq_one_iff_adj]

theorem petersen_preserves_signed_difference {G : Type} [AddCommGroup G] (S : Set G)
    (f : PetersenVertex ↪ G)
    (hi : ∀ u v, (addCayley S).edist (f u) (f v) = petersenGraph.edist u v)
    {a b c d : PetersenVertex} (hab : a ≠ b) (hcd : c ≠ d)
    (he : f a - f b = f c - f d ∨ f a - f b = -(f c - f d)) :
    petersenGraph.Adj a b ↔ petersenGraph.Adj c d := by
  have cayley (u v : PetersenVertex) (huv : u ≠ v) :
      petersenGraph.Adj u v ↔ f v - f u ∈ S ∨ f u - f v ∈ S := by
    rw [← petersen_cayley_adj S f hi, addCayley_adj]
    have hne : f u ≠ f v := fun h => huv (f.injective h)
    simp [hne, sub_eq_add_neg, add_comm]
  rw [cayley a b hab, cayley c d hcd]
  rcases he with he | he
  · have h : f b - f a = f d - f c := by
      simpa only [neg_sub] using congrArg Neg.neg he
    rw [he, h]
  · rw [neg_sub] at he
    have h : f b - f a = f c - f d := by
      simpa only [neg_sub] using congrArg Neg.neg he
    rw [he, h, or_comm]
