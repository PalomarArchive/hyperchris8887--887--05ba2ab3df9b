module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open Filter Finset Real
namespace Erdos887
/-- Five is the least uniform bound. The threshold may depend on C. -/
theorem sharp : IsLeast {K : ℕ | ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ K} 5 := by
  sorry

/-- The answer to the value question is five. -/
def erdos_887.parts.i.answer : ℕ := 5

/-- For each positive constant the eventual bound is five. -/
theorem erdos_887.parts.i : ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ erdos_887.parts.i.answer :=
  by sorry

/-- A uniform finite bound exists. -/
theorem erdos_887.parts.ii : ∃ K, ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ K :=
  by sorry

end Erdos887
