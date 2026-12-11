import Mathlib

def wishpool_target_prop : Prop := by
  let petersen : SimpleGraph {A : Finset (Fin 5) // A.card = 2} :=
    { Adj := fun A B => A ≠ B ∧ Disjoint A.val B.val
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let admits : ℕ → Prop := fun n =>
    ∃ (Γ : Type) (finiteΓ : Fintype Γ) (groupΓ : AddCommGroup Γ),
      @Fintype.card Γ finiteΓ = n ∧
        (letI : AddCommGroup Γ := groupΓ
         ∃ (S : Set Γ) (f : {A : Finset (Fin 5) // A.card = 2} ↪ Γ),
           ∀ u v, (SimpleGraph.addCayley S).edist (f u) (f v) = petersen.edist u v)
  exact IsLeast {n : ℕ | admits n} (16 : ℕ)
