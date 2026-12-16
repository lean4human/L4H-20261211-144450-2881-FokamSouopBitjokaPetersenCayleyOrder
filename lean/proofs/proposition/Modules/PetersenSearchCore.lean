import Mathlib.Data.Nat.Basic

def petersenLabels : List ℕ := [3, 12, 9, 17, 6, 10, 18, 5, 20, 24]

def petersenEdge (i j : ℕ) : Bool :=
  petersenLabels[i]! &&& petersenLabels[j]! == 0

def hostDifference (a b x y : ℕ) : ℕ :=
  let first := (x / b + a - y / b) % a
  let second := (x % b + b - y % b) % b
  min (first * b + second) (((a - first) % a) * b + ((b - second) % b))

def newPairs (a b x : ℕ) (old : List ℕ) : List (ℕ × Bool) :=
  (List.range old.length).map fun j => (hostDifference a b x old[j]!, petersenEdge old.length j)

def bitsOf (kind : Bool) : List (ℕ × Bool) → ℕ
  | [] => 0
  | (d, edge) :: rest => (if edge == kind then 2 ^ d else 0) ||| bitsOf kind rest

def maskSearch (a b : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, xs, edges, nonedges => (List.range (a*b)).any fun x =>
    !xs.contains x &&
      let facts := newPairs a b x xs
      let yes := edges ||| bitsOf true facts
      let no := nonedges ||| bitsOf false facts
      ((yes &&& no) == 0) && maskSearch a b fuel (xs ++ [x]) yes no
