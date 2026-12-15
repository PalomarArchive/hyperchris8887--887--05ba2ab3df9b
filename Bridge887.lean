-- Formal Conjectures statements adapted from 887.lean (Apache-2.0).
-- Copyright 2025 The Formal Conjectures Authors.
import Erdos887
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter Finset Real
namespace Erdos887

private theorem window (n : ℕ) (pos : n ≠ 0) (C : ℝ) :
    (Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊).filter (fun d => d ∣ n) =
    n.divisors.filter (fun (d : ℕ) => √n < (d : ℝ) ∧ (d : ℝ) < √n + C * √(√n)) := by
  have root : √(√n) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    norm_num
  ext d
  simp only [mem_filter, mem_Ioo, Nat.mem_divisors,
    Nat.floor_lt (Real.sqrt_nonneg _), Nat.lt_ceil, root]
  exact ⟨fun h => ⟨⟨h.2, pos⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩

theorem sharp : IsLeast {K : ℕ | ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ K} 5 := by
  have eq : {K : ℕ | ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
      #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ K} =
      {K : ℕ | ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (n.divisors.filter fun (d : ℕ) => Real.sqrt n < (d : ℝ) ∧
          (d : ℝ) < Real.sqrt n + C * Real.sqrt (Real.sqrt n)).card ≤ K} := by
    ext K
    simp only [Set.mem_setOf_eq]
    apply forall_congr'
    intro C
    apply forall_congr'
    intro _
    rw [← Filter.eventually_atTop]
    apply Filter.eventually_congr
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [window n hn.ne' C]
  rw [eq]
  exact Erdos887Verification.optimal

def erdos_887.parts.i.answer : ℕ := 5

theorem erdos_887.parts.i : ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ erdos_887.parts.i.answer :=
  sharp.1

theorem erdos_887.parts.ii : ∃ K, ∀ C > (0 : ℝ), ∀ᶠ n in atTop,
    #{ d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ) / 4)⌉₊ | d ∣ n } ≤ K :=
  ⟨5, sharp.1⟩

#print axioms sharp
#print axioms erdos_887.parts.i
#print axioms erdos_887.parts.ii
end Erdos887
