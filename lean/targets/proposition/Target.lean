import Mathlib

noncomputable def ramseyResidue (p x : ℝ) : ℝ := x - (⌊x/p⌋ : ℝ) * p

noncomputable def ramseyCircleGap (p : ℝ) (m : ℕ) (u β : ℝ) : ℝ := by
  classical
  let xs := ((Finset.range m).image fun k =>
    ramseyResidue p (-u*(k : ℝ)^2-β*k)).sort (· ≤ ·)
  let adjacent := (xs.zip xs.tail).map (fun pair => pair.2-pair.1)
  exact (adjacent ++ [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

noncomputable def ramseyMaxGap (p : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  sSup (Set.range fun β : ℝ => ramseyCircleGap p m u β)

def ramseyRationalGapMaximum : Prop :=
  ∀ p M : ℕ, 2 ≤ p → 2 ≤ M → ∀ u : ℚ,
    (∃ g : ℚ, (g : ℝ) = ramseyMaxGap p M u) ∧
    ∃ i j m : ℕ, i < j ∧ j < M ∧ m < j-i ∧
      ramseyMaxGap p M u =
        ramseyCircleGap p M u ((p : ℝ)*m/(j-i : ℕ) - (u : ℝ)*(i+j : ℕ))

def wishpool_target_prop : Prop :=
  ramseyRationalGapMaximum
