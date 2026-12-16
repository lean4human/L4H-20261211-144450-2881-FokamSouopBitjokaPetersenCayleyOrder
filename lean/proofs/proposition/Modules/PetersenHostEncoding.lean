import PetersenFiniteSearch
import PetersenDifferenceInvariance

private def code {a b : ℕ} (x : ZMod a × ZMod b) : ℕ := x.1.val * b + x.2.val

private theorem code_div {a b : ℕ} [NeZero b] (x : ZMod a × ZMod b) :
    code x / b = x.1.val := by
  unfold code
  rw [Nat.mul_comm, Nat.mul_add_div (NeZero.pos b), Nat.div_eq_of_lt (ZMod.val_lt x.2), Nat.add_zero]

private theorem code_mod {a b : ℕ} [NeZero b] (x : ZMod a × ZMod b) :
    code x % b = x.2.val := Nat.mul_add_mod_of_lt (ZMod.val_lt x.2)

private theorem code_injective (a b : ℕ) [NeZero a] [NeZero b] :
    Function.Injective (code : ZMod a × ZMod b → ℕ) := by
  intro x y h
  apply Prod.ext
  · apply ZMod.val_injective a
    simpa only [code_div] using congrArg (· / b) h
  · apply ZMod.val_injective b
    simpa only [code_mod] using congrArg (· % b) h

private theorem code_lt {a b : ℕ} [NeZero a] [NeZero b] (x : ZMod a × ZMod b) :
    code x < a * b := by
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt x.2
  have h3 := Nat.mul_le_mul_right b (show x.1.val + 1 ≤ a by omega)
  rw [Nat.add_mul, Nat.one_mul] at h3
  unfold code
  omega

private theorem zmod_val_diff {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x - y).val = (x.val + n - y.val) % n := by
  have h := ZMod.val_lt y
  have hs : y.val ≤ x.val + n := by omega
  have he : (↑(x.val + n - y.val) : ZMod n) = x - y := by
    rw [Nat.cast_sub hs, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id, ZMod.cast_id]
  rw [← he, ZMod.val_natCast]

private theorem zmod_val_neg_mod {n : ℕ} [NeZero n] (x : ZMod n) :
    (-x).val = (n - x.val) % n := by
  simpa using zmod_val_diff (0 : ZMod n) x

private theorem hostDifference_code {a b : ℕ} [NeZero a] [NeZero b]
    (x y : ZMod a × ZMod b) :
    hostDifference a b (code x) (code y) = min (code (x-y)) (code (-(x-y))) := by
  unfold hostDifference
  simp only [code_div, code_mod]
  unfold code
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
    zmod_val_neg_mod, zmod_val_diff]

private theorem signed_diff_of_hostDifference {a b : ℕ} [NeZero a] [NeZero b]
    {x y p q : ZMod a × ZMod b}
    (h : hostDifference a b (code x) (code y) = hostDifference a b (code p) (code q)) :
    x-y = p-q ∨ x-y = -(p-q) := by
  rw [hostDifference_code, hostDifference_code] at h
  simp only [Nat.min_def] at h
  split at h <;> split at h
  · exact Or.inl (code_injective a b h)
  · exact Or.inr (code_injective a b h)
  · exact Or.inr (by simpa using congrArg Neg.neg (code_injective a b h))
  · exact Or.inl (by simpa using congrArg Neg.neg (code_injective a b h))

private def labelSet (i : Fin 10) : Finset (Fin 5) :=
  Finset.univ.filter fun j => petersenLabels[i.val]!.testBit j.val

private theorem labelSet_card (i : Fin 10) : (labelSet i).card = 2 := by
  fin_cases i <;> decide

private def labelVertex (i : Fin 10) : PetersenVertex := ⟨labelSet i, labelSet_card i⟩

private theorem labelVertex_inj : Function.Injective labelVertex := by
  decide

private theorem labelEdge (i j : Fin 10) : petersenEdge i.val j.val = true ↔
    petersenGraph.Adj (labelVertex i) (labelVertex j) := by
  have h : ∀ a b : Fin 10, petersenEdge a.val b.val = true ↔
      (labelVertex a ≠ labelVertex b ∧ Disjoint (labelVertex a).val (labelVertex b).val) := by decide
  exact h i j

private def labelIndex (i : ℕ) : Fin 10 := ⟨i % 10, Nat.mod_lt _ (by decide)⟩

private theorem labelIndex_val {i : ℕ} (hi : i < 10) : (labelIndex i).val = i :=
  Nat.mod_eq_of_lt hi

theorem cayley_host_feasible {G : Type} [AddCommGroup G] (a b : ℕ) [NeZero a] [NeZero b]
    (e : G ≃+ ZMod a × ZMod b) (S : Set G) (f : PetersenVertex ↪ G)
    (hi : ∀ u v, (SimpleGraph.addCayley S).edist (f u) (f v) = petersenGraph.edist u v) :
    ∃ c : ℕ → ℕ, feasibleLabels a b c ∧ c 0 = 0 := by
  let x (i : ℕ) := e (f (labelVertex (labelIndex i)) - f (labelVertex 0))
  let c (i : ℕ) := code (x i)
  refine ⟨c, ⟨fun i _ => code_lt (x i), ?_, ?_⟩, ?_⟩
  · intro i j hi' hj' hne he
    have h1 := code_injective a b he
    have h2 := e.injective h1
    have h3 := f.injective (sub_left_injective h2)
    have h4 := labelVertex_inj h3
    exact hne (by simpa only [labelIndex_val hi', labelIndex_val hj'] using congrArg Fin.val h4)
  · intro i j p q hji hi' hqp hp' heq
    have hj' : j < 10 := by omega
    have hq' : q < 10 := by omega
    have hab : labelVertex (labelIndex i) ≠ labelVertex (labelIndex j) := by
      intro he
      have hv := congrArg Fin.val (labelVertex_inj he)
      simp only [labelIndex_val hi', labelIndex_val hj'] at hv
      omega
    have hcd : labelVertex (labelIndex p) ≠ labelVertex (labelIndex q) := by
      intro he
      have hv := congrArg Fin.val (labelVertex_inj he)
      simp only [labelIndex_val hp', labelIndex_val hq'] at hv
      omega
    have hd := signed_diff_of_hostDifference heq
    have hd' (u v : ℕ) :
        x u - x v = e (f (labelVertex (labelIndex u)) - f (labelVertex (labelIndex v))) := by
      rw [← map_sub]
      congr 1
      abel
    simp only [hd', ← map_neg] at hd
    have hadj := petersen_preserves_signed_difference S f hi hab hcd
      (hd.imp (fun h => e.injective h) (fun h => e.injective h))
    have hem := (labelEdge (labelIndex i) (labelIndex j)).trans
      (hadj.trans (labelEdge (labelIndex p) (labelIndex q)).symm)
    apply Bool.eq_iff_iff.mpr
    simpa only [labelIndex_val hi', labelIndex_val hj', labelIndex_val hp', labelIndex_val hq'] using hem
  · have hzero : labelIndex 0 = 0 := rfl
    simp [c, x, hzero, code]
