import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Card

/-- Positions in the permutation are zero-based. -/
def EggeFishburnTenThirteen.isFishburn (word : List ℕ) : Prop :=
  ∀ i j, i + 1 < j → j < word.length →
    ¬ (word.getD i 0 = word.getD j 0 + 1 ∧ word.getD j 0 + 1 < word.getD (i + 1) 0)

/-- An occurrence substitutes strictly increasing values for the ranks of a
classical pattern and selects the resulting subsequence of the permutation. -/
def EggeFishburnTenThirteen.occurs (pattern word : List ℕ) : Prop :=
  let ranks := pattern.foldr max 0
  ∃ values : ℕ → ℕ,
    (∀ r, 1 ≤ r → r < ranks → values r < values (r + 1)) ∧
    (∀ r, 1 ≤ r → r ≤ ranks → values r ∈ word) ∧
    (pattern.map values).Sublist word

/-- Permutations of 1 through n that are Fishburn and avoid every listed pattern. -/
def EggeFishburnTenThirteen.avoiders (n : ℕ) (patterns : List (List ℕ)) : Set (List ℕ) :=
  {word | word.Perm (List.range' 1 n) ∧ EggeFishburnTenThirteen.isFishburn word ∧
    ∀ pattern ∈ patterns, ¬ EggeFishburnTenThirteen.occurs pattern word}

/-- The Catalan binomial sum with k ranging from 1 through n. -/
def EggeFishburnTenThirteen.binomialCatalan (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (n - 1).choose (k - 1) * catalan (n - k)

/-- Eric S. Egge, arXiv:2208.01484v1, §10, Conjecture 10.13. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let a := (EggeFishburnTenThirteen.avoiders n [[2, 4, 1, 3], [2, 4, 3, 1]]).ncard
    let b := (EggeFishburnTenThirteen.avoiders n [[2, 4, 3, 1], [3, 2, 4, 1]]).ncard
    a = b ∧ b = EggeFishburnTenThirteen.binomialCatalan n
