import Mathlib

open SimpleGraph Finset

abbrev PetersenVertex := {A : Finset (Fin 5) // A.card = 2}

def petersenGraph : SimpleGraph PetersenVertex where
  Adj A B := A ≠ B ∧ Disjoint A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev ClebschGroup := Fin 4 → ZMod 2

def clebschGen : Set ClebschGroup := fun f =>
  3 ≤ (univ.filter (fun i : Fin 4 => f i = 1)).card

def clebschCoords (A : PetersenVertex) : ClebschGroup :=
  fun i => if i.castSucc ∈ A.val then 1 else 0

theorem clebschCoords_injective : Function.Injective clebschCoords := by
  decide

theorem clebschAdj (A B : PetersenVertex) :
    (addCayley clebschGen).Adj (clebschCoords A) (clebschCoords B) ↔ petersenGraph.Adj A B := by
  rw [addCayley_adj]
  have h : ∀ A B : PetersenVertex,
      (clebschCoords A ≠ clebschCoords B ∧
        ((3 ≤ (univ.filter (fun i : Fin 4 => (-clebschCoords A + clebschCoords B) i = 1)).card) ∨
          (3 ≤ (univ.filter (fun i : Fin 4 => (-clebschCoords B + clebschCoords A) i = 1)).card))) ↔
        (A ≠ B ∧ Disjoint A.val B.val) := by decide
  exact h A B

theorem petersenCommon (A B : PetersenVertex) (h : A ≠ B) (hn : ¬ petersenGraph.Adj A B) :
    ∃ C, petersenGraph.Adj A C ∧ petersenGraph.Adj B C := by
  have hw : ∀ A B : PetersenVertex, A ≠ B → ¬ petersenGraph.Adj A B →
      ∃ C, petersenGraph.Adj A C ∧ petersenGraph.Adj B C := by
    simp only [petersenGraph]
    decide
  exact hw A B h hn

theorem clebschEmb_isometric (A B : PetersenVertex) :
    (addCayley clebschGen).edist (clebschCoords A) (clebschCoords B) = petersenGraph.edist A B := by
  by_cases h : A = B
  · subst B
    simp
  by_cases ha : petersenGraph.Adj A B
  · rw [edist_eq_one_iff_adj.mpr ha, edist_eq_one_iff_adj.mpr ((clebschAdj A B).mpr ha)]
  obtain ⟨C, hAC, hBC⟩ := petersenCommon A B h ha
  rw [edist_eq_two_iff.mpr ⟨h, ha, C, hAC, hBC⟩,
      edist_eq_two_iff.mpr ⟨fun e => h (clebschCoords_injective e), fun e => ha ((clebschAdj A B).mp e),
        clebschCoords C, (clebschAdj A C).mpr hAC, (clebschAdj B C).mpr hBC⟩]

theorem clebsch_host :
    ∃ (Γ : Type) (finiteΓ : Fintype Γ) (groupΓ : AddCommGroup Γ),
      @Fintype.card Γ finiteΓ = 16 ∧
        (letI : AddCommGroup Γ := groupΓ
         ∃ (S : Set Γ) (f : PetersenVertex ↪ Γ),
           ∀ u v, (addCayley S).edist (f u) (f v) = petersenGraph.edist u v) := by
  refine ⟨ClebschGroup, inferInstance, inferInstance, ?_, clebschGen,
      ⟨clebschCoords, clebschCoords_injective⟩, clebschEmb_isometric⟩
  simp [ClebschGroup, ZMod.card]
