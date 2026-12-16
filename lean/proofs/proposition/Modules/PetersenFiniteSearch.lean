import Mathlib
import PetersenSearchCore

def pairConsistent (p q : ℕ × Bool) : Bool :=
  p.1 != q.1 || p.2 == q.2

def searchHost (a b : ℕ) : ℕ → List ℕ → List (ℕ × Bool) → Bool
  | 0, _, _ => true
  | fuel + 1, old, pairs => (List.range (a*b)).any fun x =>
    !old.contains x &&
      let new := newPairs a b x old
      new.all (fun r => (pairs ++ new).all (pairConsistent r)) &&
        searchHost a b fuel (old ++ [x]) (pairs ++ new)

def feasibleLabels (a b : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < 10, f i < a*b) ∧
  (∀ i j, i < 10 → j < 10 → i ≠ j → f i ≠ f j) ∧
  ∀ i j p q, j < i → i < 10 → q < p → p < 10 →
    hostDifference a b (f i) (f j) = hostDifference a b (f p) (f q) →
    petersenEdge i j = petersenEdge p q

private def prefixLabels (f : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map f

private def feasiblePairs (a b n : ℕ) (f : ℕ → ℕ) (pairs : List (ℕ × Bool)) : Prop :=
  ∀ r ∈ pairs, ∃ i j, j < i ∧ i < n ∧ r = (hostDifference a b (f i) (f j), petersenEdge i j)

theorem search_complete (a b : ℕ) (f : ℕ → ℕ) (hf : feasibleLabels a b f)
    (fuel n : ℕ) (hlen : fuel + n = 10) (pairs : List (ℕ × Bool))
    (hp : feasiblePairs a b n f pairs) :
    searchHost a b fuel (prefixLabels f n) pairs = true := by
  induction fuel generalizing n pairs with
  | zero => rfl
  | succ fuel ih =>
    have hn : n < 10 := by omega
    simp only [searchHost, List.any_eq_true]
    refine ⟨f n, List.mem_range.mpr (hf.1 n hn), ?_⟩
    have hprev : f n ∉ prefixLabels f n := by
      intro he
      obtain ⟨j, hj, he⟩ := List.mem_map.mp he
      have hj' := List.mem_range.mp hj
      exact hf.2.1 j n (by omega) hn (by omega) he
    have hlen' : (prefixLabels f n).length = n := by simp [prefixLabels]
    have hnew : ∀ r ∈ newPairs a b (f n) (prefixLabels f n),
        ∃ j, j < n ∧ r = (hostDifference a b (f n) (f j), petersenEdge n j) := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
      have hj' := List.mem_range.mp hj
      refine ⟨j, by rwa [hlen'] at hj', ?_⟩
      rw [hlen']
      have he : (prefixLabels f n)[j]! = f j := by
        rw [getElem!_pos (prefixLabels f n) j hj']
        simp [prefixLabels]
      rw [he]
    have hp' : feasiblePairs a b (n + 1) f
        (pairs ++ newPairs a b (f n) (prefixLabels f n)) := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨i, j, hji, hi, he⟩ := hp r hr
        exact ⟨i,j,hji,by omega,he⟩
      · obtain ⟨j,hj,he⟩ := hnew r hr
        exact ⟨n,j,hj,by omega,he⟩
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨by simpa using hprev, ?_, ?_⟩
    · intro r hr s hs
      obtain ⟨j,hj,rfl⟩ := hnew r hr
      obtain ⟨p,q,hqp,hp,rfl⟩ := hp' s hs
      unfold pairConsistent
      by_cases he : hostDifference a b (f n) (f j) = hostDifference a b (f p) (f q)
      · simp [hf.2.2 n j p q hj hn hqp (by omega) he]
      · simp [he]
    · simpa only [prefixLabels, List.range_succ, List.map_append, List.map_cons, List.map_nil] using
        ih (n + 1) (by omega) _ hp'
