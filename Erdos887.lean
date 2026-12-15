module
/-
Erdős Problem 887 and the Optimal Bound for Divisors Near the Square Root
Christopher Bowes

Lean 4.35.0-rc2 port of the single-file proof.
The three final statements and the axiom check appear at the end.
The project includes the Apache 2.0 license for adaptations from OpenAI.
-/
public import OAI.NumberTheory.Vojta.Main
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import OAI.NumberTheory.Vojta.Geometry.Birational.PoleCriterion
public import OAI.NumberTheory.Vojta.Statements
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Ring.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.RingTheory.MvPolynomial.Localization
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Powerset
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Quotient
public import OAI.NumberTheory.Vojta.KrullDimension
public import OAI.NumberTheory.Vojta.Geometry.Birational.BigPullback
public import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
public import OAI.NumberTheory.Vojta.Comparison.GeneralType
public import Mathlib.RingTheory.Derivation.Basic
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
/-! ## Erdos887/Arithmetic.lean -/
section
/-!
# Erdős 887: arithmetic and algebraic groundwork

The coefficient pair `(s, h)` represents the monic quadratic
`T^2 + 2*s*T + h`. Its discriminant is `4*(s^2-h)`.
-/

set_option autoImplicit false

namespace Erdos887

def evalQuadratic (p : ℚ × ℚ) (a : ℚ) : ℚ :=
  a ^ 2 + 2 * p.1 * a + p.2

/-- The arithmetic set in Theorem 2 of the strong Bombieri–Lang manuscript.
    Integer square values include zero. -/
def sixSquareSet (a : Fin 6 → ℚ) : Set (ℚ × ℚ) :=
  {p | p.1 ^ 2 ≠ p.2 ∧
    ∀ i, ∃ x : ℤ, (x : ℚ) ^ 2 = evalQuadratic p (a i)}

/-- Exact target, expressed in the unique rational coefficient coordinates
    for monic quadratics of degree two. -/
def SixSquareTheorem : Prop :=
  ∀ a : Fin 6 → ℚ, Function.Injective a → (sixSquareSet a).Finite

/-- Two distinct prescribed values determine a monic quadratic. -/
theorem coeffs_eq_of_two_values {a b : ℚ} (hab : a ≠ b)
    {p q : ℚ × ℚ}
    (ha : evalQuadratic p a = evalQuadratic q a)
    (hb : evalQuadratic p b = evalQuadratic q b) : p = q := by
  rcases p with ⟨s, h⟩
  rcases q with ⟨u, v⟩
  change a ^ 2 + 2*s*a + h = a ^ 2 + 2*u*a + v at ha
  change b ^ 2 + 2*s*b + h = b ^ 2 + 2*u*b + v at hb
  have hm : (a-b)*(s-u) = 0 := by
    linear_combination (1/2 : ℚ) * ha - (1/2 : ℚ) * hb
  have hsu : s = u := sub_eq_zero.mp
    ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hab))
  subst u
  have hhv : h = v := by linear_combination ha
  subst v
  rfl

/-- A choice of the six integral square roots for each admissible pair. -/
noncomputable def squareRootTuple (a : Fin 6 → ℚ)
    (p : ↥(sixSquareSet a)) : Fin 6 → ℤ :=
  fun i => Classical.choose (p.property.2 i)

theorem squareRootTuple_spec (a : Fin 6 → ℚ)
    (p : ↥(sixSquareSet a)) (i : Fin 6) :
    (squareRootTuple a p i : ℚ) ^ 2 = evalQuadratic p.val (a i) :=
  Classical.choose_spec (p.property.2 i)

/-- Distinct coefficient pairs give distinct chosen square-root tuples. -/
theorem squareRootTuple_injective (a : Fin 6 → ℚ)
    (ha : Function.Injective a) : Function.Injective (squareRootTuple a) := by
  intro p q heq
  apply Subtype.ext
  have hab : a 0 ≠ a 1 := by
    intro h
    exact (by decide : (0 : Fin 6) ≠ 1) (ha h)
  have heval (i : Fin 6) : evalQuadratic p.val (a i) =
      evalQuadratic q.val (a i) := by
    calc
      _ = (squareRootTuple a p i : ℚ)^2 := (squareRootTuple_spec a p i).symm
      _ = (squareRootTuple a q i : ℚ)^2 := by rw [congrFun heq i]
      _ = _ := squareRootTuple_spec a q i
  exact coeffs_eq_of_two_values hab (heval 0) (heval 1)

/-- At the affine-coordinate level, the zero-discriminant locus is precisely
    the union of the sign lines. This is not yet a statement about schemes,
    log general type, or OpenAI's exceptional set. -/
theorem zero_discriminant_iff_signs (a : Fin 6 → ℚ) (s h : ℚ)
    (x : Fin 6 → ℚ)
    (hx : ∀ i, x i ^ 2 = a i ^ 2 + 2*s*a i + h) :
    h = s ^ 2 ↔ ∀ i, x i = s + a i ∨ x i = -(s + a i) := by
  constructor
  · intro hh i
    have hz : (x i - (s + a i)) * (x i + (s + a i)) = 0 := by
      linear_combination hx i + hh
    rcases mul_eq_zero.mp hz with hp | hm
    · exact Or.inl (sub_eq_zero.mp hp)
    · exact Or.inr (by linarith only [hm])
  · intro hs
    have hi := hx 0
    rcases hs 0 with hp | hm
    · rw [hp] at hi
      linear_combination -hi
    · rw [hm] at hi
      linear_combination -hi

/-- Numerical implication used to eliminate non-log-general-type curves.
    The inputs are still geometric facts to be proved for the surface. -/
theorem log_degree_positive (g b : ℕ) (hb : 0 < b)
    (hineq : 0 ≤ 4*(g : ℤ) - 4 + (b : ℤ)) :
    0 < 2*(g : ℤ) - 2 + (b : ℤ) := by
  omega

/-- Exact preservation of the Pell equation by its recurrence. -/
theorem pell_step (w t : ℤ) (hp : w^2 - 3*t^2 = -2) :
    (2*w+3*t)^2 - 3*(w+2*t)^2 = -2 := by
  linear_combination hp

/-- The five square identities, without the asymptotic or divisibility claim. -/
theorem pell_five_values (w t : ℚ) (hp : w^2 - 3*t^2 = -2) :
    let p : ℚ × ℚ := ((w^2-13)/2, 36)
    evalQuadratic p 0 = 6^2 ∧
    evalQuadratic p 3 = (3*t)^2 ∧
    evalQuadratic p 4 = (2*w)^2 ∧
    evalQuadratic p 9 = (3*w)^2 ∧
    evalQuadratic p 12 = (6*t)^2 := by
  dsimp [evalQuadratic]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · linear_combination 3 * hp
  · ring1
  · ring1
  · linear_combination 12 * hp

#print axioms coeffs_eq_of_two_values
#print axioms squareRootTuple_injective
#print axioms zero_discriminant_iff_signs
#print axioms log_degree_positive
#print axioms pell_step
#print axioms pell_five_values

end Erdos887
end

/-! ## ModelBridge.lean -/
section
/-! Conditional bridge using the definitions in OpenAI family 383. -/
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Vojta
namespace Erdos887Bridge

abbrev StrongBL := StrongBombieriLang

/-- The geometric inclusion sufficient for finiteness required on the algebraic-closure base
    change, using the upstream definition rather than a new exceptional set.
    `L` must later be instantiated by the geometric discriminant locus. -/
def ExceptionalContainment {X : Scheme.{0}} (π : X ⟶ sp ℚ)
    (B : Set X) (L : Set ↥(pullback π (barMap ℚ) : Scheme.{0})) : Prop :=
  exceptionalUnion (geom π) (proj π ⁻¹' B) ⊆
    (proj π ⁻¹' B) ∪ L

/-- Translate the geometric classification to the precise exceptional set
    `E` appearing in the upstream integral-section theorem. -/
theorem exceptional_projection {X : Scheme.{0}} (π : X ⟶ sp ℚ)
    (B : Set X) (L : Set ↥(pullback π (barMap ℚ) : Scheme.{0}))
    (hExc : ExceptionalContainment π B L) :
    E π B ⊆ proj π '' ((proj π ⁻¹' B) ∪ L) := by
  exact Set.image_mono hExc

/-- Only subvarieties meeting the complement of the proposed exceptional
set need to be of log general type. No converse classification is needed. -/
theorem containment_of_generalType {X : Scheme.{0}} (π : X ⟶ sp ℚ)
    (B : Set X) (L : Set ↥(pullback π (barMap ℚ) : Scheme.{0}))
    (h : ∀ (Y : Scheme.{0}) (i : Y ⟶ pullback π (barMap ℚ)),
      IsPositiveDimensionalSubvariety i →
      ¬ Set.range i ⊆ (proj π ⁻¹' B) ∪ L →
      GeneralType (i ≫ geom π) (i ⁻¹' (proj π ⁻¹' B))) :
    ExceptionalContainment π B L := by
  intro x hx
  rcases hx with hb | ⟨Y, i, hi, _, hbad, hx⟩
  · exact Or.inl hb
  · by_contra hout
    exact hbad (h Y i hi (fun hs => hout (hs hx)))

def boundaryOpen {X : Scheme.{0}} (B : Set X) (hB : IsClosed B) : X.Opens :=
  ⟨Bᶜ, hB.isOpen_compl⟩

/-- The bridge takes as input Theorem C(ii). The hypotheses after
    `a` specify the required surface, integral model, identification of its
    geometric exceptional locus, and injection of arithmetic solutions into
    integral sections avoiding that locus. Constructing them is the remaining
    geometric formalization problem. -/
theorem six_square_finite_of_model (strong_bombieri_lang : StrongBL)
    (a : Fin 6 → ℚ)
    {X : Scheme.{0}} (π : X ⟶ sp ℚ) [GeometricallyIntegral π]
    (hp : Projective π)
    (B : Set X) (hB : IsClosed B) (hBproper : B ≠ Set.univ)
    (hpair : Pair π B)
    (L : Set ↥(pullback π (barMap ℚ) : Scheme.{0}))
    (hExc : ExceptionalContainment π B L)
    {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    [Algebra A ℚ] [IsFractionRing A ℚ]
    {M : Scheme.{0}} (m : M ⟶ sp A)
    [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m]
    (e : pullback m (spMap (algebraMap A ℚ)) ≅
      pullback ((boundaryOpen B hB).ι ≫ π)
        (spMap (algebraMap ℚ ℚ)))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _)
    (encode : ↥(_root_.Erdos887.sixSquareSet a) → sectionsOf m)
    (hencode : Function.Injective encode)
    (havoid : ∀ p : ↥(_root_.Erdos887.sixSquareSet a),
      Set.range (sectionBC (encode p) (spMap (algebraMap A ℚ)) ≫
        e.hom ≫ pullback.fst _ _ ≫ (boundaryOpen B hB).ι)
        ⊆ (proj π '' ((proj π ⁻¹' B) ∪ L))ᶜ) :
    (_root_.Erdos887.sixSquareSet a).Finite := by
  classical
  have hFG : (⊤ : IntermediateField ℚ ℚ).FG := by
    have eq : (⊤ : IntermediateField ℚ ℚ) = ⊥ := by
      apply le_bot_iff.mp
      exact fun x _ => IntermediateField.algebraMap_mem _ x
    rw [eq]
    exact IntermediateField.fg_bot
  have hBL := strong_bombieri_lang (K := ℚ) (K' := ℚ)
    hFG π hp B hB hBproper hpair hFG
  have hf := hBL.2 (A := A) (M := M) m e he
  let Good : Set (sectionsOf m) := {s |
    Set.range (sectionBC s (spMap (algebraMap A ℚ)) ≫
      e.hom ≫ pullback.fst _ _ ≫ (boundaryOpen B hB).ι)
      ⊆ (E π B)ᶜ}
  have hfinite : Good.Finite := hf
  let f : ↥(_root_.Erdos887.sixSquareSet a) → ↥Good := fun p =>
    ⟨encode p, by
      change Set.range (sectionBC (encode p) (spMap (algebraMap A ℚ)) ≫
        e.hom ≫ pullback.fst _ _ ≫ (boundaryOpen B hB).ι)
        ⊆ (E π B)ᶜ
      exact (havoid p).trans (Set.compl_subset_compl.mpr (exceptional_projection π B L hExc))⟩
  have hf_injective : Function.Injective f := by
    intro p q hpq
    apply hencode
    exact congrArg Subtype.val hpq
  let : Finite ↥Good := Set.finite_coe_iff.mpr hfinite
  let : Finite ↥(_root_.Erdos887.sixSquareSet a) :=
    Finite.of_injective f hf_injective
  exact Set.finite_coe_iff.mp inferInstance


#print axioms containment_of_generalType
#print axioms exceptional_projection
#print axioms six_square_finite_of_model

end Erdos887Bridge
end OAI.NumberTheory.Vojta
end

/-! ## Erdos887/UpperBound.lean -/
section
/-! Reduction of the strict upper-window bound to six-square finiteness.
Centering at the floor of twice the square root avoids sorting the divisors. -/
namespace Erdos887

noncomputable def window (C : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact n.divisors.filter fun d =>
    Real.sqrt n < d ∧ (d : ℝ) < Real.sqrt n + C * Real.sqrt (Real.sqrt n)

private theorem sum_bounds {C : ℝ} {n d e : ℕ} (h : d * e = n)
    (lo : Real.sqrt n < d)
    (hi : (d : ℝ) < Real.sqrt n + C * Real.sqrt (Real.sqrt n)) :
    2 * Real.sqrt n < (d : ℝ) + e ∧ (d : ℝ) + e < 2 * Real.sqrt n + C^2 := by
  have hd : 0 < (d : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) lo
  have he : (d : ℝ) * e = n := by exact_mod_cast h
  have iden : ((d : ℝ) + e - 2 * Real.sqrt n) * d = (d - Real.sqrt n)^2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hs : ((d : ℝ) - Real.sqrt n)^2 < (C * Real.sqrt (Real.sqrt n))^2 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at hs
  constructor
  · apply lt_of_mul_lt_mul_right _ hd.le
    nlinarith [sq_pos_of_pos (sub_pos.mpr lo)]
  · apply lt_of_mul_lt_mul_right _ hd.le
    nlinarith [mul_le_mul_of_nonneg_left lo.le (sq_nonneg C)]

private theorem sum_injective {n d e u v : ℕ} (h : d * e = n) (k : u * v = n)
    (hd : Real.sqrt n < d) (hu : Real.sqrt n < u) (hs : d + e = u + v) :
    d = u := by
  have he : (d : ℝ) * e = n := by exact_mod_cast h
  have hv : (u : ℝ) * v = n := by exact_mod_cast k
  have hh : (d : ℝ) + e = u + (v : ℝ) := by exact_mod_cast hs
  have hprod : ((d : ℝ) - u) * (d - v) = 0 := by
    linear_combination (d : ℝ) * hh - he + hv
  rcases mul_eq_zero.mp hprod with a | b
  · exact_mod_cast sub_eq_zero.mp a
  · have := mul_lt_mul_of_pos_left hd (lt_of_le_of_lt (Real.sqrt_nonneg _) hu)
    have h' := mul_le_mul_of_nonneg_right hu.le (Real.sqrt_nonneg (n : ℝ))
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), congrArg (fun x : ℝ => (u : ℝ) * x)
      (sub_eq_zero.mp b)]

private theorem uniform_bound (H : SixSquareTheorem) (B : ℕ) :
    ∃ N : ℕ, ∀ a : Fin 6 → Fin B, Function.Injective a →
      ∀ p ∈ sixSquareSet (fun i => ((a i).val : ℚ)), (p.1^2 - p.2)/4 < N := by
  let A := {a : Fin 6 → Fin B // Function.Injective a}
  let S := fun a : A => sixSquareSet (fun i => ((a.val i).val : ℚ))
  have hf : (⋃ a : A, S a).Finite := by
    apply Set.finite_iUnion
    intro a
    apply H
    intro i j hij
    apply a.property
    apply Fin.ext
    exact Nat.cast_injective (R := ℚ) hij
  obtain ⟨b, hb⟩ := (hf.image (fun p => (p.1^2 - p.2)/4)).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨N, fun a ha p hp => lt_of_le_of_lt (hb ?_) hN⟩
  exact ⟨p, Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hp⟩, rfl⟩

/-- The upper half of Theorem 1, conditional on Theorem 2. -/
theorem eventual_five (H : SixSquareTheorem) (C : ℝ) (_hC : 0 < C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (window C n).card ≤ 5 := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_gt (C^2 + 1)
  obtain ⟨N, hN⟩ := uniform_bound H B
  refine ⟨N+1, fun n hn => ?_⟩
  by_contra! hcard
  obtain ⟨f⟩ : Nonempty (Fin 6 ↪ ↥(window C n)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe]
      omega)
  let d := fun i => (f i).val
  let e := fun i => n / d i
  have hw (i) : d i ∈ n.divisors ∧ Real.sqrt n < d i ∧
      (d i : ℝ) < Real.sqrt n + C * Real.sqrt (Real.sqrt n) :=
    Finset.mem_filter.mp (f i).property
  have hde (i) : d i * e i = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp (hw i).1).1
  let s := ⌊2 * Real.sqrt n⌋₊
  have hs : (s : ℝ) ≤ 2 * Real.sqrt n := Nat.floor_le (by positivity)
  have ht : 2 * Real.sqrt n < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have bounds (i) : s < d i + e i ∧ d i + e i < s + B := by
    obtain ⟨hl, hu⟩ := sum_bounds (hde i) (hw i).2.1 (hw i).2.2
    constructor
    · exact_mod_cast hs.trans_lt hl
    · have h : (d i : ℝ) + e i < (s : ℝ) + B := by linarith
      exact_mod_cast h
  let a : Fin 6 → Fin B := fun i => ⟨d i + e i - s, by have := bounds i; omega⟩
  have add (i) : s + (a i).val = d i + e i := Nat.add_sub_of_le (bounds i).1.le
  have inj : Function.Injective a := by
    intro i j hij
    apply f.injective
    apply Subtype.ext
    apply sum_injective (hde i) (hde j) (hw i).2.1 (hw j).2.1
    rw [← add i, ← add j, hij]
  let p : ℚ × ℚ := (s, (s : ℚ)^2 - 4*n)
  have hp : p ∈ sixSquareSet (fun i => ((a i).val : ℚ)) := by
    constructor
    · have pos : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
      dsimp [p]
      linarith
    · intro i
      refine ⟨(d i : ℤ) - e i, ?_⟩
      have ha : (s : ℚ) + (a i).val = d i + (e i : ℚ) := by exact_mod_cast add i
      have hm : (d i : ℚ) * e i = n := by exact_mod_cast hde i
      dsimp [evalQuadratic, p]
      push_cast
      rw [← hm, show ((a i).val : ℚ) = d i + (e i : ℚ) - s by linarith]
      ring1
  have hlt := hN a inj p hp
  dsimp [p] at hlt
  have h : (N : ℚ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  linarith

#print axioms eventual_five
end Erdos887
end

/-! ## Erdos887/Affine.lean -/
section
namespace Erdos887

/-- Integral points on the affine chart of the diagonal quadrics, off every
sign line. The first and last offsets can be arbitrary distinct rationals.
The equations use cleared denominators and include two tautologies. -/
def affinePoints (a : Fin 6 → ℚ) : Set (Fin 6 → ℤ) :=
  {x | (∀ i, (a 5 - a 0) * ((x i : ℚ)^2 - (x 0 : ℚ)^2) =
      (a i - a 0) * ((x 5 : ℚ)^2 - (x 0 : ℚ)^2 + (a 5 - a 0)*(a i - a 5))) ∧
    ¬ ∃ t : ℚ, ∀ i, (x i : ℚ) = t + a i ∨ (x i : ℚ) = -(t + a i)}

theorem squareRootTuple_mem (a : Fin 6 → ℚ) (ha : Function.Injective a)
    (p : ↥(sixSquareSet a)) : squareRootTuple a p ∈ affinePoints a := by
  constructor
  · intro i
    rw [squareRootTuple_spec, squareRootTuple_spec, squareRootTuple_spec]
    unfold evalQuadratic
    ring1
  · rintro ⟨t, ht⟩
    have eq (i) : evalQuadratic p.val (a i) = evalQuadratic (t, t^2) (a i) := by
      rw [← squareRootTuple_spec a p i]
      rcases ht i with h | h <;> rw [h] <;> dsimp [evalQuadratic] <;> ring1
    have hne : a 0 ≠ a 5 := ha.ne (by decide)
    have h := coeffs_eq_of_two_values hne (eq 0) (eq 5)
    exact p.property.1 (by rw [h])

theorem sixSquare_of_affine
    (H : ∀ a : Fin 6 → ℚ, Function.Injective a → (affinePoints a).Finite) :
    SixSquareTheorem := by
  intro a ha
  let f : ↥(sixSquareSet a) → ↥(affinePoints a) :=
    fun p => ⟨squareRootTuple a p, squareRootTuple_mem a ha p⟩
  let : Finite ↥(affinePoints a) := Set.finite_coe_iff.mpr (H a ha)
  exact Set.finite_coe_iff.mp (Finite.of_injective f
    (fun _ _ h => squareRootTuple_injective a ha (congrArg Subtype.val h)))

#print axioms sixSquare_of_affine
end Erdos887
end

/-! ## IntegralModel.lean -/
section
/-! Scheme-theoretic closure of the affine equations in six-dimensional affine space.
Contracting the ideal from ℚ clears all denominators at once. -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta MvPolynomial
namespace Erdos887
noncomputable section
variable (a : Fin 6 → ℚ)

def quadric (i : Fin 6) : MvPolynomial (Fin 6) ℚ :=
  C (a 5 - a 0) * (X i ^ 2 - X 0 ^ 2) -
  C (a i - a 0) * (X 5 ^ 2 - X 0 ^ 2 + C ((a 5 - a 0) * (a i - a 5)))

def equations := Ideal.span (Set.range (quadric a))

def integralIdeal : Ideal (MvPolynomial (Fin 6) ℤ) :=
  Ideal.comap (MvPolynomial.map (algebraMap ℤ ℚ)) (equations a)

abbrev Coordinates := MvPolynomial (Fin 6) ℤ ⧸ integralIdeal a

theorem vanishes (x : ↥(affinePoints a)) :
    integralIdeal a ≤ RingHom.ker (eval x.val) := by
  let f := algebraMap ℤ ℚ
  let g := eval (fun i => f (x.val i))
  have hg : equations a ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [g, quadric, map_add, map_sub, map_mul, eval_C, map_pow, eval_X]
    exact sub_eq_zero.mpr (x.property.1 i)
  have he : g.comp (MvPolynomial.map f) = f.comp (eval x.val) := by
    ext <;> simp [g]
  intro p hp
  have h := RingHom.mem_ker.mp (hg (Ideal.mem_comap.mp hp))
  change (g.comp (MvPolynomial.map f)) p = 0 at h
  rw [he, RingHom.comp_apply] at h
  exact RingHom.mem_ker.mpr ((Int.cast_injective (α := ℚ)) (by simpa [f] using h))

def evaluate (x : ↥(affinePoints a)) : Coordinates a →+* ℤ :=
  Ideal.Quotient.lift _ (eval x.val) (fun _ hp => RingHom.mem_ker.mp (vanishes a x hp))

theorem evaluate_X (x : ↥(affinePoints a)) (i : Fin 6) :
    evaluate a x (Ideal.Quotient.mk _ (X i)) = x.val i := by
  rw [evaluate, Ideal.Quotient.lift_mk, eval_X]

def model : sp (Coordinates a) ⟶ sp ℤ := spMap (algebraMap ℤ (Coordinates a))

instance : IsSeparated (model a) := by unfold model spMap; infer_instance
instance : QuasiCompact (model a) := by unfold model spMap; infer_instance
instance : LocallyOfFiniteType (model a) := by
  unfold model spMap
  apply HasRingHomProperty.Spec_iff.mpr
  apply RingHom.finiteType_algebraMap.mpr
  infer_instance

def integralSection (x : ↥(affinePoints a)) : sectionsOf (model a) := by
  refine ⟨spMap (evaluate a x), ?_⟩
  have hi : (evaluate a x).comp (algebraMap ℤ (Coordinates a)) = RingHom.id ℤ :=
    Subsingleton.elim _ _
  unfold model spMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hi]
  exact Spec.map_id _

theorem integralSection_injective : Function.Injective (integralSection a) := by
  intro x y he
  have h := Spec.map_injective (congrArg Subtype.val he)
  apply Subtype.ext
  funext i
  rw [← evaluate_X a x i, ← evaluate_X a y i]
  exact congrArg (fun f => CommRingCat.Hom.hom f (Ideal.Quotient.mk (integralIdeal a) (X i))) h

def encode (ha : Function.Injective a) (p : ↥(sixSquareSet a)) : sectionsOf (model a) :=
  integralSection a ⟨squareRootTuple a p, squareRootTuple_mem a ha p⟩

theorem encode_injective (ha : Function.Injective a) : Function.Injective (encode a ha) := by
  intro p q h
  exact squareRootTuple_injective a ha (congrArg Subtype.val (integralSection_injective a h))

#print axioms encode_injective
end
end Erdos887
end

/-! ## GenericFibre.lean -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta MvPolynomial
open scoped nonZeroDivisors TensorProduct
namespace Erdos887
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable (a : Fin 6 → ℚ)

theorem rational_equations :
    Ideal.map (algebraMap (MvPolynomial (Fin 6) ℤ) (MvPolynomial (Fin 6) ℚ))
      (integralIdeal a) = equations a := by
  exact IsLocalization.map_under (ℤ⁰.map (C (σ := Fin 6))) _ (equations a)

abbrev rationalRing := MvPolynomial (Fin 6) ℚ ⧸
  (integralIdeal a).map (algebraMap _ (MvPolynomial (Fin 6) ℚ))

def genericEquiv : (Coordinates a ⊗[ℤ] ℚ) ≃ₐ[Coordinates a] rationalRing a := by
  let M := Algebra.algebraMapSubmonoid (Coordinates a) ℤ⁰
  have eq : M = Algebra.algebraMapSubmonoid (Coordinates a) (ℤ⁰.map (C (σ := Fin 6))) := by
    unfold M Algebra.algebraMapSubmonoid
    have e : algebraMap ℤ (Coordinates a) =
        (algebraMap (MvPolynomial (Fin 6) ℤ) (Coordinates a)).comp C := Subsingleton.elim _ _
    rw [e]
    exact (Submonoid.map_map _ (algebraMap (MvPolynomial (Fin 6) ℤ) (Coordinates a)).toMonoidHom C.toMonoidHom).symm
  haveI : IsLocalization M (rationalRing a) := by
    rw [eq]
    infer_instance
  exact IsLocalization.algEquiv M (Coordinates a ⊗[ℤ] ℚ) (rationalRing a)

def genericFibre :
    pullback (model a) (spMap (algebraMap ℤ ℚ)) ≅ sp (rationalRing a) :=
  pullbackSpecIso ℤ (Coordinates a) ℚ ≪≫
    Scheme.Spec.mapIso (genericEquiv a).symm.toRingEquiv.toCommRingCatIso.op
theorem unique_to_rat {R : Type} [CommRing R] (f g : sp R ⟶ sp ℚ) : f = g := by
  let F := Scheme.Spec
  let A := Opposite.op (CommRingCat.of R)
  let B := Opposite.op (CommRingCat.of ℚ)
  have he : ∀ i j : A ⟶ B, i = j := by
    intro i j
    apply Quiver.Hom.unop_inj
    apply CommRingCat.hom_ext
    exact Subsingleton.elim _ _
  have aux (i j : F.obj A ⟶ F.obj B) : i = j := by
    have h := congrArg (fun z : A ⟶ B => F.map z) (he (F.preimage i) (F.preimage j))
    simpa using h
  exact aux f g


theorem genericFibre_over :
    (genericFibre a).inv ≫ pullback.snd _ _ = spMap (algebraMap ℚ (rationalRing a)) := by
  apply unique_to_rat

#print axioms genericFibre_over
end
end Erdos887
end

/-! ## Avoidance.lean -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta MvPolynomial
namespace Erdos887
noncomputable section

/-- Cleared discriminant using the two extreme coordinates. -/
def disc (q : ℚ) (x y : ℤ) : ℤ :=
  ((q.den : ℤ)^2 * (y^2 - x^2) - q.num^2)^2 - 4 * q.num^2 * q.den^2 * x^2

theorem disc_value (q s h : ℚ) (x y : ℤ)
    (hx : (x : ℚ)^2 = h) (hy : (y : ℚ)^2 = q^2 + 2*s*q + h) :
    (disc q x y : ℚ) = 4 * (q.den : ℚ)^4 * q^2 * (s^2-h) := by
  unfold disc
  push_cast
  rw [← Rat.den_mul_eq_num q, hx, hy]
  ring1

variable (a : Fin 6 → ℚ)

theorem disc_ne (ha : Function.Injective a) (p : ↥(sixSquareSet a)) :
    disc (a 5 - a 0) (squareRootTuple a p 0) (squareRootTuple a p 5) ≠ 0 := by
  let q := a 5 - a 0
  have hq : q ≠ 0 := sub_ne_zero.mpr (ha.ne (by decide))
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hp : (p.val.1 + a 0)^2 - evalQuadratic p.val (a 0) ≠ 0 := by
    unfold evalQuadratic
    intro he
    apply p.property.1
    linear_combination he
  have he := disc_value q (p.val.1 + a 0) _ _ (squareRootTuple a p 5)
    (squareRootTuple_spec a p 0) (by
      rw [squareRootTuple_spec]
      unfold evalQuadratic q
      ring1)
  intro h
  rw [show disc q _ _ = 0 from h, Int.cast_zero] at he
  exact (show 4 * (q.den : ℚ)^4 * q^2 * ((p.val.1 + a 0)^2 - evalQuadratic p.val (a 0)) ≠ 0
    by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))
      (pow_ne_zero _ hq)) hp) he.symm

def delta : Coordinates a :=
  let q := a 5 - a 0
  let x (i : Fin 6) : Coordinates a := Ideal.Quotient.mk _ (X i)
  ((q.den : Coordinates a)^2 * (x 5^2 - x 0^2) - q.num^2)^2 -
    4 * q.num^2 * (q.den : Coordinates a)^2 * x 0^2

theorem eval_delta (x : ↥(affinePoints a)) :
    evaluate a x (delta a) = disc (a 5 - a 0) (x.val 0) (x.val 5) := by
  simp [delta, disc, evaluate_X, map_ofNat]

def bad : Set (sp (Coordinates a)) :=
  {z : PrimeSpectrum (Coordinates a) | delta a ∈ z.asIdeal}

theorem avoids (ha : Function.Injective a) (p : ↥(sixSquareSet a)) :
    Set.range (sectionBC (encode a ha p) (spMap (algebraMap ℤ ℚ)) ≫ pullback.fst _ _) ⊆
      (bad a)ᶜ := by
  unfold sectionBC
  rw [pullback.lift_fst]
  rintro _ ⟨z, rfl⟩ h
  let x : ↥(affinePoints a) := ⟨squareRootTuple a p, squareRootTuple_mem a ha p⟩
  let w : PrimeSpectrum ℚ := z
  change algebraMap ℤ ℚ (evaluate a x (delta a)) ∈ w.asIdeal at h
  rw [eval_delta, Ideal.eq_bot_of_prime (I := w.asIdeal), Ideal.mem_bot] at h
  exact disc_ne a ha p (by simpa [x] using h)

#print axioms avoids
end
end Erdos887
end

/-! ## Erdos887/Sharpness.lean -/
section
/-! Write the odd Pell coordinates as w = 2j+1 and t = 2k+1. -/
namespace Erdos887

private theorem pell_large (L : ℕ) :
    ∃ j k : ℤ, L ≤ k ∧ 0 ≤ j ∧ j^2+j = 3*k^2+3*k := by
  induction L with
  | zero => exact ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
  | succ L ih =>
    obtain ⟨j, k, hk, hj, he⟩ := ih
    refine ⟨2*j+3*k+2, j+2*k+1, by omega, by omega, ?_⟩
    linear_combination he

private theorem width {C : ℝ} (hc : 2 * Real.sqrt 3 < C) :
    ∃ L : ℕ, ∀ k : ℝ, L ≤ k →
      (6*k+10)^2 < C^2 * (3*k^2+3*k-4) := by
  have hc' : 12 < C^2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  obtain ⟨L, hL⟩ := exists_nat_gt ((220 + 4*C^2) / (3*C^2-36))
  refine ⟨L+1, fun k hk => ?_⟩
  push_cast at hk
  have hk' : 1 ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have h : 220 + 4*C^2 < k * (3*C^2-36) :=
    (div_lt_iff₀ (by linarith)).mp (by linarith)
  nlinarith [mul_lt_mul_of_pos_right h (show 0 < k by linarith),
    mul_le_mul_of_nonneg_left hk' (sq_nonneg C)]

private theorem in_window {C : ℝ} {M k r a : ℤ} {n : ℕ}
    (hc : 0 < C) (hm : 6 ≤ M) (hn : (n : ℤ) = M^2-9)
    (hwidth : (6*(k : ℝ)+10)^2 < C^2 * ((M : ℝ)-1))
    (hr : 0 < r) (hr' : r ≤ 6*k+9)
    (he : 0 ≤ M+a-r) (hp : (M+r)*(M+a-r) = M^2-9) :
    (M+r).toNat ∈ window C n := by
  have hd : ((M+r).toNat : ℤ) = M+r := Int.toNat_of_nonneg (by omega)
  have hn' : 0 < (n : ℤ) := by nlinarith
  have hm' : (6 : ℝ) ≤ M := by exact_mod_cast hm
  have hs : Real.sqrt n ^ 2 = (M : ℝ)^2-9 := by
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast hn
  have hlo : (M : ℝ)-1 < Real.sqrt n := by
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hhi : Real.sqrt n < M := by nlinarith
  have hd' : ((M+r).toNat : ℝ) = (M : ℝ)+r := by exact_mod_cast hd
  have hw : 6*(k : ℝ)+10 < C * Real.sqrt (Real.sqrt n) := by
    have hu := mul_lt_mul_of_pos_left hlo (sq_pos_of_pos hc)
    have hh : (6*(k : ℝ)+10)^2 < (C * Real.sqrt (Real.sqrt n))^2 := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      exact hwidth.trans hu
    nlinarith [show 0 ≤ C * Real.sqrt (Real.sqrt n) by positivity]
  apply Finset.mem_filter.mpr
  refine ⟨Nat.mem_divisors.mpr ⟨⟨(M+a-r).toNat, ?_⟩, by omega⟩, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    rw [Int.natCast_mul, hd, Int.toNat_of_nonneg he, hp, hn]
  · have : (0 : ℝ) < r := by exact_mod_cast hr
    linarith
  · have : (r : ℝ) ≤ 6*(k : ℝ)+9 := by exact_mod_cast hr'
    linarith

private theorem five {s : Finset ℕ} {a b c d e : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (he : e ∈ s) :
    5 ≤ s.card := by
  have sub : ({a,b,c,d,e} : Finset ℕ) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at h
  exact h

/-- Arbitrarily large nonsquares attain at least five, independently of Theorem 2. -/
theorem sharpness (C : ℝ) (hc : 2 * Real.sqrt 3 < C) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ¬ IsSquare n ∧ 5 ≤ (window C n).card := by
  obtain ⟨L, hL⟩ := width hc
  obtain ⟨j, k, hk, hj, pell⟩ := pell_large (L+N+10)
  have hk' : (10 : ℤ) ≤ k := by omega
  have hj₁ : 3*k < 2*j := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 2*j) h]
  have hj₂ : j ≤ 2*k := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (by omega : 0 ≤ 2*k) h.le]
  let M := 3*k^2+3*k-3
  have hm : 6*k+10 ≤ M := by dsimp [M]; nlinarith
  have hm' : 6 ≤ M := by omega
  let n := (M^2-9).toNat
  have hn : (n : ℤ) = M^2-9 := Int.toNat_of_nonneg (by nlinarith)
  have hn' : M < (n : ℤ) := by nlinarith
  refine ⟨n, by omega, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have eq : (n : ℤ) = (r : ℤ)*r := by exact_mod_cast hr
    rcases lt_or_ge (r : ℤ) M with h | h
    · nlinarith [mul_self_le_mul_self (Int.natCast_nonneg r)
        (show (r : ℤ) ≤ M-1 by omega)]
    · nlinarith [mul_self_le_mul_self (by omega : 0 ≤ M) h]
  · have hw : (6*(k : ℝ)+10)^2 < C^2 * ((M : ℝ)-1) := by
      have hh := hL k (by exact_mod_cast (show (L : ℤ) ≤ k by omega))
      dsimp [M]
      push_cast
      linarith
    have hpos : 0 < C := by linarith [Real.sqrt_nonneg 3]
    have h0 := in_window (r := 3) (a := 0) hpos hm' hn hw
      (by omega) (by omega) (by omega) (by ring1)
    have h3 := in_window (r := 3*k+3) (a := 3) hpos hm' hn hw
      (by omega) (by omega) (by omega) (by dsimp [M]; ring1)
    have h4 := in_window (r := 2*j+3) (a := 4) hpos hm' hn hw
      (by omega) (by omega) (by omega) (by dsimp [M]; linear_combination -4 * pell)
    have h9 := in_window (r := 3*j+6) (a := 9) hpos hm' hn hw
      (by omega) (by omega) (by omega) (by dsimp [M]; linear_combination -9 * pell)
    have h12 := in_window (r := 6*k+9) (a := 12) hpos hm' hn hw
      (by omega) (by omega) (by omega) (by dsimp [M]; ring1)
    exact five (by omega) (by omega) (by omega) (by omega) h0 h3 h4 h9 h12

#print axioms sharpness
end Erdos887
end

/-! ## Reduction.lean -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Erdos887Bridge
namespace Erdos887
noncomputable section
set_option maxHeartbeats 220000

/-- The projective exceptional set only needs to be bounded by the
boundary and the pullback of the discriminant-zero subset of the chart. -/
def degeneracy (a : Fin 6 → ℚ) {X : Scheme.{0}} (π : X ⟶ sp ℚ)
    (B : Set X) (closed : IsClosed B)
    (chart : sp (rationalRing a) ≅ (boundaryOpen B closed).toScheme) :
    Set ↥(pullback π (barMap ℚ) : Scheme.{0}) :=
  proj π ⁻¹' (((genericFibre a).hom ≫ chart.hom ≫ (boundaryOpen B closed).ι) ''
    (pullback.fst (model a) (spMap (algebraMap ℤ ℚ)) ⁻¹' bad a))

/-- Geometric input for a fixed tuple. The chart and exceptional locus
are specified independently of any integral points or sections. -/
def Compactification (a : Fin 6 → ℚ) : Prop :=
  ∃ (X : Scheme.{0}) (π : X ⟶ sp ℚ) (B : Set X) (closed : IsClosed B)
    (chart : sp (rationalRing a) ≅ (boundaryOpen B closed).toScheme),
    GeometricallyIntegral π ∧ Projective π ∧ B ≠ Set.univ ∧ Pair π B ∧
    ExceptionalContainment π B (degeneracy a π B closed chart)

variable {a : Fin 6 → ℚ}

theorem finite_of_compactification (bl : StrongBombieriLang)
    (ha : Function.Injective a) (c : Compactification a) :
    (sixSquareSet a).Finite := by
  obtain ⟨X, π, B, closed, chart, integral, projective, proper, pair, exc⟩ := c
  let lines := degeneracy a π B closed chart
  let W := boundaryOpen B closed
  let g := spMap (algebraMap ℚ ℚ)
  have ig : g = 𝟙 _ := unique_to_rat _ _
  have : IsIso g := by rw [ig]; infer_instance
  let t := asIso (pullback.fst (W.ι ≫ π) g)
  let e := genericFibre a ≪≫ chart ≪≫ t.symm
  have he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
    apply (cancel_epi (genericFibre a).inv).mp
    exact unique_to_rat _ _
  apply six_square_finite_of_model bl a π projective B closed proper
    pair lines exc (model a) e he
    (encode a ha) (encode_injective a ha)
  intro p
  have hs : e.hom ≫ pullback.fst _ _ ≫ W.ι =
      (genericFibre a).hom ≫ chart.hom ≫ W.ι := by
    change ((genericFibre a).hom ≫ chart.hom ≫ t.inv) ≫ t.hom ≫ W.ι = _
    simp
  rw [hs]
  rintro _ ⟨z, rfl⟩ h
  let f := (genericFibre a).hom ≫ chart.hom ≫ W.ι
  let y := sectionBC (encode a ha p) (spMap (algebraMap ℤ ℚ)) z
  change f y ∈ proj π '' ((proj π ⁻¹' B) ∪ lines) at h
  obtain ⟨u, hu, eq⟩ := h
  rcases hu with hb | hd
  · have hb' : f y ∈ B := eq ▸ (show proj π u ∈ B from hb)
    exact (chart.hom ((genericFibre a).hom y)).property hb'
  · obtain ⟨w, hw, hw'⟩ := hd
    have same : w = y := f.isOpenEmbedding.injective (hw'.trans eq)
    subst w
    exact avoids a ha p ⟨z, rfl⟩ hw

def Geometry : Prop :=
  ∀ a : Fin 6 → ℚ, Function.Injective a → Compactification a

theorem sixSquare_of_geometry (bl : StrongBombieriLang) (geo : Geometry) :
    SixSquareTheorem := by
  intro a ha
  exact finite_of_compactification bl ha (geo a ha)

theorem upper_of_geometry (bl : StrongBombieriLang) (geo : Geometry)
    (C : ℝ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (window C n).card ≤ 5 :=
  eventual_five (sixSquare_of_geometry bl geo) C hc

#print axioms upper_of_geometry
end
end Erdos887
end

/-! ## Closure.lean -/
section
/-! The scheme-theoretic closure of the affine chart in projective six-space. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Erdos887Bridge
namespace Erdos887
noncomputable section

abbrev P6 := PSpace (Option (Fin 6))

/-- The extra coordinate is z, indexed by none. -/
def projectivize : 𝔸(Fin 6; sp ℚ) ⟶ sp ℚ ⨯ P6 :=
  let e : {j : Option (Fin 6) // j ≠ none} ≃ Fin 6 :=
    (Equiv.optionSubtype none ⟨Equiv.refl _, rfl⟩).symm
  AffineSpace.reindex e (sp ℚ) ≫ PSpace.ofAffine (sp ℚ) none

-- Reindexing proof adapted from openai/math, Transcendence/Geo/Proj/Projective.lean.
instance : IsOpenImmersion projectivize := by
  let S := sp ℚ
  let i : Option (Fin 6) := none
  let e : { j // j ≠ i } ≃ Fin 6 :=
    (Equiv.optionSubtype i ⟨Equiv.refl _, rfl⟩).symm
  have : IsIso (AffineSpace.reindex e S) := by
    refine ⟨AffineSpace.reindex e.symm S, ?_, ?_⟩
    · have h₁ := (AffineSpace.reindex_comp (TypeCat.ofHom e.symm) (TypeCat.ofHom e) S).symm
      exact h₁.trans ((congrArg (fun f : Fin 6 → Fin 6 => AffineSpace.reindex f S)
        (funext e.apply_symm_apply)).trans (AffineSpace.reindex_id S))
    · have h₂ := (AffineSpace.reindex_comp (TypeCat.ofHom e) (TypeCat.ofHom e.symm) S).symm
      exact h₂.trans ((congrArg (fun f : {j // j ≠ i} → {j // j ≠ i} => AffineSpace.reindex f S)
        (funext e.symm_apply_apply)).trans (AffineSpace.reindex_id S))
  change IsOpenImmersion (AffineSpace.reindex e S ≫ PSpace.ofAffine S i)
  infer_instance

variable (a : Fin 6 → ℚ)

def inclusion : sp (rationalRing a) ⟶ sp (MvPolynomial (Fin 6) ℚ) :=
  spMap (Ideal.Quotient.mk _)

instance : IsClosedImmersion (inclusion a) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

def affineEmbedding : sp (rationalRing a) ⟶ sp ℚ ⨯ P6 :=
  inclusion a ≫
    (AffineSpace.SpecIso (Fin 6) (CommRingCat.of ℚ)).inv ≫ projectivize

instance : IsImmersion (affineEmbedding a) := by
  unfold affineEmbedding
  infer_instance

instance : QuasiCompact (affineEmbedding a) := by

  infer_instance

abbrev surface := (affineEmbedding a).image

def projection : surface a ⟶ sp ℚ := (affineEmbedding a).imageι ≫ prod.fst

theorem projection_projective : Projective (projection a) := by
  refine ⟨Option (Fin 6), inferInstance, (affineEmbedding a).imageι ≫ prod.snd, ?_⟩
  unfold projection
  change IsClosedImmersion (prod.lift ((affineEmbedding a).imageι ≫ prod.fst) ((affineEmbedding a).imageι ≫ prod.snd))
  rw [← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
  infer_instance

def boundary : Set (surface a) := (affineEmbedding a).toImage.opensRangeᶜ

theorem boundary_closed : IsClosed (boundary a) :=
  (affineEmbedding a).toImage.opensRange.isOpen.isClosed_compl

def surfaceChart : sp (rationalRing a) ≅
    (boundaryOpen (boundary a) (boundary_closed a)).toScheme :=
  (affineEmbedding a).toImage.isoOpensRange ≪≫
    Scheme.isoOfEq _ (by ext; simp [boundaryOpen, boundary])

/-- The diagonal point with square roots aᵢ witnesses a nonempty chart. -/
def diagonal : rationalRing a →+* ℚ := by
  apply Ideal.Quotient.lift _ (MvPolynomial.eval a)
  have he : equations a ≤ RingHom.ker (MvPolynomial.eval a) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [quadric, map_add, map_sub, map_mul, MvPolynomial.eval_C,
      map_pow, MvPolynomial.eval_X]
    ring1
  intro p hp
  rw [rational_equations] at hp
  exact RingHom.mem_ker.mp (he hp)

theorem boundary_proper : boundary a ≠ Set.univ := by
  let z : sp ℚ := (inferInstance : Nonempty (PrimeSpectrum ℚ)).some
  let x := spMap (diagonal a) z
  intro h
  have hx : (affineEmbedding a).toImage x ∈ boundary a := h.symm ▸ Set.mem_univ _
  exact hx ⟨x, rfl⟩

/-- The remaining hypotheses refer to the specific closure constructed above. -/
def SurfaceGeometry : Prop :=
  ∀ a : Fin 6 → ℚ, Function.Injective a →
    GeometricallyIntegral (projection a) ∧
    Pair (projection a) (boundary a) ∧
    ExceptionalContainment (projection a) (boundary a)
      (degeneracy a (projection a) (boundary a) (boundary_closed a) (surfaceChart a))

theorem geometry_of_surface (h : SurfaceGeometry) : Geometry := by
  intro a ha
  obtain ⟨hi, hp, he⟩ := h a ha
  exact ⟨surface a, projection a, boundary a, boundary_closed a, surfaceChart a,
    hi, projection_projective a, boundary_proper a, hp, he⟩

#print axioms geometry_of_surface
#print axioms projection_projective
#print axioms surfaceChart
end
end Erdos887
end

/-! ## Erdos887/Branch.lean -/
section
/-! Independence of the branch square classes by simple-root parity. -/
namespace Erdos887
open Polynomial
variable {K : Type*} [Field K]

theorem simple_root_nonsquare {p : K[X]} {r : K} (hp : p ≠ 0)
    (hr : rootMultiplicity r p = 1) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) p) := by
  rintro ⟨x, hx⟩
  let f := algebraMap K[X] (RatFunc K)
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hd := x.denom_ne_zero
  have hfd : f x.denom ≠ 0 := (map_ne_zero_iff f hinj).mpr hd
  have he : p * (x.denom * x.denom) = x.num * x.num := by
    apply hinj
    rw [map_mul, map_mul, map_mul, hx]
    have hn : x * f x.denom = f x.num :=
      ((div_eq_iff hfd).mp x.num_div_denom).symm
    change x * x * (f x.denom * f x.denom) = f x.num * f x.num
    rw [← hn]
    ring1
  have h₁ := mul_ne_zero hd hd
  have h₂ := mul_ne_zero hp h₁
  have h₃ : x.num * x.num ≠ 0 := he ▸ h₂
  have h := congrArg (rootMultiplicity r) he
  rw [rootMultiplicity_mul h₂, rootMultiplicity_mul h₁, rootMultiplicity_mul h₃, hr] at h
  omega

/-- Any nonempty subproduct of linear factors with distinct roots
is nonsquare even after multiplying by any nonzero constant. -/
theorem branch_independent {ι : Type*} (r : ι → K) (hr : Function.Injective r)
    (s : Finset ι) (hs : s.Nonempty) (c : K) (hc : c ≠ 0) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) (C c * ∏ i ∈ s, (X - C (r i)))) := by
  classical
  obtain ⟨i, hi⟩ := hs
  rw [← Finset.mul_prod_erase s (fun j => X - C (r j)) hi]
  let q := ∏ j ∈ s.erase i, (X - C (r j))
  have hq : ¬ q.IsRoot (r i) := by
    unfold IsRoot q
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hr.ne (Finset.mem_erase.mp hj).1.symm)
  have hq' : q ≠ 0 := fun h => hq (by rw [h]; simp)
  have h₁ := mul_ne_zero (X_sub_C_ne_zero (r i)) hq'
  have h₂ := mul_ne_zero (C_ne_zero.mpr hc) h₁
  apply simple_root_nonsquare (r := r i) h₂
  rw [rootMultiplicity_mul h₂, rootMultiplicity_mul h₁,
    rootMultiplicity_eq_zero (not_isRoot_C _ _ hc), rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero hq]

#print axioms branch_independent
end Erdos887
end

/-! ## Erdos887/Radicals.lean -/
section
/-! A square root cannot enter the field generated by other independent radicals. -/
namespace Erdos887
open IntermediateField
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [CharZero E]

omit [CharZero E] in
private theorem split_element {s : Set E} {r : E}
    (hr : r^2 ∈ adjoin F s) (hn : r ∉ adjoin F s)
    {w : E} (hw : w ∈ adjoin F (insert r s)) :
    ∃ a ∈ adjoin F s, ∃ b ∈ adjoin F s, w = a+b*r := by
  let L := adjoin F s
  induction hw using adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨0, L.zero_mem, 1, L.one_mem, by simp⟩
    · exact ⟨x, subset_adjoin F s hx, 0, L.zero_mem, by simp⟩
  | algebraMap x => exact ⟨_, L.algebraMap_mem x, 0, L.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨_, L.add_mem ha hc, _, L.add_mem hb hd, by ring1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    exact ⟨_, L.add_mem (L.mul_mem ha hc) (L.mul_mem (L.mul_mem hb hd) hr),
      _, L.add_mem (L.mul_mem ha hd) (L.mul_mem hb hc), by ring1⟩
  | inv x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    by_cases h : a+b*r = 0
    · exact ⟨0, L.zero_mem, 0, L.zero_mem, by simp [h]⟩
    have hc : a-b*r ≠ 0 := by
      intro he
      have nb : b ≠ 0 := by
        intro hz
        apply h
        simpa [hz] using (sub_eq_zero.mp he).trans (by rw [hz, zero_mul])
      apply hn
      rw [show r = a/b by rw [sub_eq_zero.mp he, mul_div_cancel_left₀ _ nb]]
      exact L.div_mem ha hb
    have hd := L.sub_mem (pow_mem ha 2) (L.mul_mem (pow_mem hb 2) hr)
    refine ⟨_, L.div_mem ha hd, _, L.div_mem (L.neg_mem hb) hd, ?_⟩
    rw [div_mul_eq_mul_div, ← add_div, neg_mul, ← sub_eq_add_neg,
      show a^2-b^2*r^2 = (a-b*r)*(a+b*r) by ring1]
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

variable {ι : Type*} [DecidableEq ι] (x : ι → E)
def radicalField (F : Type*) [Field F] [Algebra F E] (s : Finset ι) :=
  adjoin F (x '' (s : Set ι))

theorem radical_descent (hx : ∀ i, x i ^ 2 ∈ (⊥ : IntermediateField F E))
    (hind : ∀ t : Finset ι, t.Nonempty → ∀ w ∈ (⊥ : IntermediateField F E),
      w^2 ≠ ∏ i ∈ t, x i ^ 2) (s t : Finset ι) (ht : t.Nonempty) (hst : Disjoint s t)
    (w : E) (hw : w ∈ radicalField x F s) : w^2 ≠ ∏ i ∈ t, x i ^ 2 := by
  induction s using Finset.induction_on generalizing t w with
  | empty => exact hind t ht w (by simpa [radicalField] using hw)
  | @insert i s hi ih =>
    rw [Finset.disjoint_insert_left] at hst
    let L := radicalField x F s
    have hn : x i ∉ L := by
      intro h
      exact ih {i} (Finset.singleton_nonempty i) (by simp [hi]) _ h (by simp)
    have hsq : x i ^ 2 ∈ L := (show (⊥ : IntermediateField F E) ≤ L from bot_le) (hx i)
    unfold radicalField at hw
    rw [Finset.coe_insert, Set.image_insert_eq] at hw
    obtain ⟨a, ha, b, hb, he⟩ := split_element hsq hn hw
    intro eq
    have hw2 : w^2 ∈ L := by
      rw [eq]
      exact L.prod_mem (fun j _ => (show (⊥ : IntermediateField F E) ≤ L from bot_le) (hx j))
    by_cases hb0 : b = 0
    · exact ih t ht hst.2 w (by simpa [he, hb0, radicalField] using ha) eq
    by_cases ha0 : a = 0
    · refine ih (insert i t) (Finset.insert_nonempty _ _) (by simp [hi, hst.2]) _
        (L.mul_mem hb hsq) ?_
      rw [Finset.prod_insert hst.1, ← eq, he, ha0]
      ring1
    have hmem : 2*a*b*x i ∈ L := by
      rw [show 2*a*b*x i = w^2-a^2-b^2*x i^2 by rw [he]; ring1]
      exact L.sub_mem (L.sub_mem hw2 (pow_mem ha 2)) (L.mul_mem (pow_mem hb 2) hsq)
    have hne := mul_ne_zero (mul_ne_zero (by norm_num : (2:E) ≠ 0) ha0) hb0
    exact hn (by
      have h := L.div_mem hmem (L.mul_mem (L.mul_mem (show (2:E) ∈ L by simp) ha) hb)
      rwa [mul_div_cancel_left₀ _ hne] at h)

/-- Uniqueness of the squarefree expansion over the ground field. -/
theorem radical_coefficients (hx : ∀ i, x i ^ 2 ∈ (⊥ : IntermediateField F E))
    (hind : ∀ t : Finset ι, t.Nonempty → ∀ w ∈ (⊥ : IntermediateField F E),
      w^2 ≠ ∏ i ∈ t, x i ^ 2) (s : Finset ι) (c : Finset ι → F)
    (hz : ∑ t ∈ s.powerset, algebraMap F E (c t) * ∏ j ∈ t, x j = 0) :
    ∀ t ⊆ s, c t = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty =>
    intro t ht
    rw [Finset.subset_empty.mp ht]
    exact (map_eq_zero_iff _ (algebraMap F E).injective).mp (by simpa using hz)
  | @insert i s hi ih =>
    let L := radicalField x F s
    let A := fun d : Finset ι → F =>
      ∑ t ∈ s.powerset, algebraMap F E (d t) * ∏ j ∈ t, x j
    have mem (d) : A d ∈ L := by
      apply L.sum_mem
      intro t ht
      apply L.mul_mem (L.algebraMap_mem _)
      apply L.prod_mem
      exact fun j hj => subset_adjoin F _ ⟨j, Finset.mem_powerset.mp ht hj, rfl⟩
    let d := fun t => c (insert i t)
    have h : A c + A d * x i = 0 := by
      rw [Finset.sum_powerset_insert hi] at hz
      refine Eq.trans ?_ hz
      unfold A
      rw [Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have hn : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
      rw [Finset.prod_insert hn]
      unfold d
      ring1
    have hd : A d = 0 := by
      by_contra hn
      have hm : x i ∈ L := by
        have eq : -(A c) / A d = x i := by
          rw [show -(A c) = A d * x i by linear_combination -h, mul_div_cancel_left₀ _ hn]
        exact eq ▸ L.div_mem (L.neg_mem (mem c)) (mem d)
      exact radical_descent x hx hind s {i} (Finset.singleton_nonempty i)
        (by simp [hi]) _ hm (by simp)
    rw [hd, zero_mul, add_zero] at h
    intro t ht
    have ht' := Finset.mem_powerset.mpr ht
    rw [Finset.powerset_insert, Finset.mem_union, Finset.mem_image] at ht'
    rcases ht' with ht' | ⟨u, hu, rfl⟩
    · exact ih c h t (Finset.mem_powerset.mp ht')
    · exact ih d hd u (Finset.mem_powerset.mp hu)

#print axioms radical_coefficients
end Erdos887
end

/-! ## Erdos887/GenericRoots.lean -/
section
namespace Erdos887
open Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero E]

/-- The basis candidates for the multiquadratic generic fibre over K(H).
The six-coordinate case has 64 squarefree monomials. -/
theorem linear_branch_coefficients [Algebra (RatFunc K) E]
    {ι : Type*} [DecidableEq ι] (r : ι → K) (hr : Function.Injective r)
    (x : ι → E)
    (hx : ∀ i, x i ^ 2 = algebraMap (RatFunc K) E
      (algebraMap K[X] (RatFunc K) (X - C (r i))))
    (s : Finset ι) (c : Finset ι → RatFunc K)
    (hz : ∑ t ∈ s.powerset, algebraMap (RatFunc K) E (c t) * ∏ j ∈ t, x j = 0) :
    ∀ t ⊆ s, c t = 0 := by
  apply radical_coefficients x _ _ s c hz
  · intro i
    rw [hx, IntermediateField.mem_bot]
    exact ⟨_, rfl⟩
  · intro t ht w hw he
    obtain ⟨u, rfl⟩ := IntermediateField.mem_bot.mp hw
    apply branch_independent r hr t ht 1 one_ne_zero
    refine ⟨u, ?_⟩
    rw [map_one, one_mul, ← pow_two]
    apply (algebraMap (RatFunc K) E).injective
    simp only [map_prod, map_pow]
    simpa only [hx] using he.symm

/-- View the branch equations as linear polynomials in H over k(S).
Their roots are -2aᵢ S - aᵢ². -/
noncomputable def branchRoot (u : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (C (-(2*u)) * X - C (u^2))

theorem branchRoot_injective [CharZero K] : Function.Injective (branchRoot (K := K)) := by
  intro u v h
  have he := IsFractionRing.injective K[X] (RatFunc K) h
  have hc := congrArg (fun p : K[X] => p.coeff 1) he
  simp [-map_pow] at hc
  exact hc

theorem six_generic_roots [CharZero K] [Algebra (RatFunc (RatFunc K)) E]
    (a : Fin 6 → K) (ha : Function.Injective a) (x : Fin 6 → E)
    (hx : ∀ i, x i ^ 2 = algebraMap (RatFunc (RatFunc K)) E
      (algebraMap (RatFunc K)[X] (RatFunc (RatFunc K)) (X - C (branchRoot (a i)))))
    (c : Finset (Fin 6) → RatFunc (RatFunc K))
    (hz : ∑ t ∈ (Finset.univ : Finset (Fin 6)).powerset,
      algebraMap (RatFunc (RatFunc K)) E (c t) * ∏ j ∈ t, x j = 0) :
    ∀ t, c t = 0 :=
  fun t => linear_branch_coefficients (branchRoot ∘ a) (branchRoot_injective.comp ha)
    x hx _ c hz t (Finset.subset_univ _)

#print axioms six_generic_roots
end Erdos887
end

/-! ## Erdos887/Expansion.lean -/
section
namespace Erdos887
open MvPolynomial
variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
variable (f : MvPolynomial (Fin 6) K →+* A) (g : B →+* A)
local notation "subsets" => Finset.powerset (Finset.univ : Finset (Fin 6))

/-- Reduce an arbitrary polynomial, one variable at a time, using the
six square equations. No division in the coefficient ring is needed. -/
theorem squarefree_expansion (hc : ∀ k, ∃ b, f (C k) = g b)
    (hs : ∀ i, ∃ b, f (X i)^2 = g b)
    (p : MvPolynomial (Fin 6) K) :
    ∃ c : Finset (Fin 6) → B, f p = ∑ t ∈ subsets, g (c t) * ∏ j ∈ t, f (X j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C k =>
    obtain ⟨b, hb⟩ := hc k
    refine ⟨fun t => if ∅ = t then b else 0, ?_⟩
    simp [apply_ite g, ite_mul, hb]
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨d, hd⟩ := hq
    refine ⟨fun t => c t + d t, ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib, hc, hd]
  | mul_X p i hp =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨b, hb⟩ := hs i
    let m := fun t : Finset (Fin 6) => ∏ j ∈ t, f (X j)
    let T := fun t : Finset (Fin 6) => if i ∈ t then t.erase i else insert i t
    let d := fun t : Finset (Fin 6) => if i ∈ t then c t * b else c t
    have step (t) : g (c t) * m t * f (X i) = g (d t) * m (T t) := by
      by_cases h : i ∈ t
      · simp only [T, d, h, ite_true, m, map_mul, ← hb]
        rw [← Finset.prod_erase_mul t (fun j => f (X j)) h]
        ring1
      · simp only [T, d, h, ite_false, m, Finset.prod_insert h]
        ring1
    refine ⟨fun u => ∑ t ∈ subsets, if T t = u then d t else 0, ?_⟩
    rw [map_mul, hc, Finset.sum_mul]
    simp only [map_sum, Finset.sum_mul, apply_ite g, map_zero, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simpa [Finset.sum_ite_eq, m] using step t

#print axioms squarefree_expansion
end Erdos887
end

/-! ## Erdos887/Domain.lean -/
section
namespace Erdos887.Surface
open Polynomial
noncomputable section
variable {K : Type*} [Field K]
abbrev Base (K : Type*) [Field K] := K[X][X]
abbrev FF (K : Type*) [Field K] := RatFunc (RatFunc K)
abbrev Ext (K : Type*) [Field K] := AlgebraicClosure (FF K)
abbrev P (K : Type*) [Field K] := MvPolynomial (Fin 6) K

def embed : Base K →+* FF K :=
  (algebraMap (RatFunc K)[X] (FF K)).comp
    (mapRingHom (algebraMap K[X] (RatFunc K)))

theorem embed_injective : Function.Injective (embed (K := K)) :=
  (IsFractionRing.injective (RatFunc K)[X] (FF K)).comp
    (Polynomial.map_injective _ (IsFractionRing.injective K[X] (RatFunc K)))

def lin (u : K) : Base K := X - C (C (-(2*u))*X-C (u^2))

theorem embed_lin (u : K) :
    embed (lin u) = algebraMap (RatFunc K)[X] (FF K) (X - C (branchRoot u)) := by
  unfold embed lin branchRoot
  rw [RingHom.comp_apply]
  congr 1
  change Polynomial.map _ _ = _
  rw [Polynomial.map_sub, map_X, map_C]

def toExt : Base K →+* Ext K := (algebraMap (FF K) (Ext K)).comp embed

def root (u : K) : Ext K :=
  (IsAlgClosed.exists_pow_nat_eq (toExt (lin u)) (by decide : 0 < 2)).choose

theorem root_sq (u : K) : root u ^ 2 = toExt (lin u) :=
  (IsAlgClosed.exists_pow_nat_eq (toExt (lin u)) (by decide : 0 < 2)).choose_spec

def constMap : K →+* Base K := C.comp C

def eqn (a : Fin 6 → K) (i : Fin 6) : P K :=
  let Z : Fin 6 → P K := MvPolynomial.X
  let k : K →+* P K := MvPolynomial.C
  k (a 5 - a 0) * (Z i^2 - Z 0^2) -
    k (a i - a 0) * (Z 5^2 - Z 0^2 + k ((a 5 - a 0)*(a i - a 5)))

def ideal (a : Fin 6 → K) := Ideal.span (Set.range (eqn a))
abbrev A (a : Fin 6 → K) := P K ⧸ ideal a
def q (a : Fin 6 → K) := Ideal.Quotient.mk (ideal a)
def point (a : Fin 6 → K) : P K →+* Ext K :=
  MvPolynomial.eval₂Hom (toExt.comp constMap) (root ∘ a)

theorem kills (a : Fin 6 → K) : ideal a ≤ RingHom.ker (point a) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  simp only [point, eqn, map_sub, map_mul, map_add, map_pow,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Function.comp_apply,
    RingHom.comp_apply, root_sq]
  simp only [lin, constMap, RingHom.comp_apply, map_sub, map_neg, map_mul,
    map_pow, map_ofNat]
  ring1

def liftPoint (a : Fin 6 → K) : A a →+* Ext K :=
  Ideal.Quotient.lift _ (point a) (fun _ hp => RingHom.mem_ker.mp (kills a hp))

variable (a : Fin 6 → K)
def coord (i : Fin 6) : A a := q a (MvPolynomial.X i)
def kmap : K →+* A a := (q a).comp MvPolynomial.C
def slope : A a :=
  (coord a 5 ^ 2 - coord a 0 ^ 2 - kmap a (a 5 ^ 2 - a 0 ^ 2)) *
    kmap a (2*(a 5 - a 0))⁻¹
def height : A a := coord a 0 ^ 2 - 2*kmap a (a 0)*slope a - kmap a (a 0)^2

def params : Base K →+* A a := eval₂RingHom (eval₂RingHom (kmap a) (slope a)) (height a)

theorem lift_coord (i : Fin 6) : liftPoint a (coord a i) = root (a i) := by
  rw [coord, liftPoint, q, Ideal.Quotient.lift_mk, point, MvPolynomial.eval₂Hom_X']
  rfl

theorem lift_const (u : K) : liftPoint a (kmap a u) = toExt (constMap u) := by
  rw [kmap, RingHom.comp_apply, liftPoint, q, Ideal.Quotient.lift_mk, point,
    MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

variable [CharZero K]
theorem lift_slope (ha : Function.Injective a) : liftPoint a (slope a) = toExt (C X) := by
  let d := 2*(a 5-a 0)
  have dn : d ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ha.ne (by decide)))
  have he : lin (a 5) - lin (a 0) - constMap (a 5^2-a 0^2) = C X * constMap d := by
    simp only [lin, constMap, d, RingHom.comp_apply, map_mul, map_neg, map_sub, map_pow, map_ofNat]
    ring1
  unfold slope
  rw [map_mul, map_sub, map_sub, map_pow, map_pow, lift_coord, lift_coord, root_sq,
    root_sq, lift_const, lift_const, ← map_sub, ← map_sub, he,
    ← map_mul, mul_assoc, ← map_mul, mul_inv_cancel₀ dn, map_one, mul_one]

theorem lift_height (ha : Function.Injective a) : liftPoint a (height a) = toExt X := by
  unfold height
  rw [map_sub, map_sub, map_pow, lift_coord, root_sq, map_mul, lift_slope a ha,
    map_mul, map_pow, lift_const]
  simp only [lin, constMap, RingHom.comp_apply, map_sub, map_neg, map_mul, map_pow, map_ofNat]
  ring1

theorem lift_params (ha : Function.Injective a) : (liftPoint a).comp (params a) = toExt := by
  have he : (liftPoint a).comp (eval₂RingHom (kmap a) (slope a)) = toExt.comp C := by
    apply Polynomial.ringHom_ext
    · intro u
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, lift_const, constMap]
    · simp [lift_slope a ha]
  apply Polynomial.ringHom_ext
  · intro p
    simpa [params] using DFunLike.congr_fun he p
  · simp [params, lift_height a ha]

theorem square_eq (ha : Function.Injective a) (i : Fin 6) :
    coord a i ^ 2 = params a (lin (a i)) := by
  have rel : kmap a (a 5-a 0)*(coord a i^2-coord a 0^2) -
      kmap a (a i-a 0)*(coord a 5^2-coord a 0^2 + kmap a ((a 5-a 0)*(a i-a 5))) = 0 := by
    have e : q a (eqn a i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span ⟨i, rfl⟩)
    simpa only [eqn, coord, kmap, RingHom.comp_apply, map_add, map_sub, map_mul, map_pow] using e
  have dn : 2*(a 5-a 0) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ha.ne (by decide)))
  have he : kmap a (2*(a 5-a 0)) * slope a =
      coord a 5^2 - coord a 0^2 - kmap a (a 5^2 - a 0^2) := by
    rw [slope, mul_left_comm, ← map_mul, mul_inv_cancel₀ dn, map_one, mul_one]
  have unit : IsUnit (kmap a (2*(a 5-a 0))) := (isUnit_iff_ne_zero.mpr dn).map _
  apply unit.mul_right_cancel
  simp only [params, lin, coe_eval₂RingHom, eval₂_X, eval₂_C, height, map_sub,
    map_mul, map_neg, map_pow, map_ofNat] at rel he ⊢
  linear_combination 2 * rel - 2 * (kmap a (a i)-kmap a (a 0)) * he

theorem prime (ha : Function.Injective a) : (ideal a).IsPrime := by
  suffices eq : ideal a = RingHom.ker (point a) by
    rw [eq]
    exact RingHom.ker_isPrime _
  apply le_antisymm (kills a)
  intro p hp
  have hc (k : K) : ∃ b, q a (MvPolynomial.C k) = params a b := by
    refine ⟨constMap k, ?_⟩
    simp [params, constMap, kmap]
  have hs (i : Fin 6) : ∃ b, q a (MvPolynomial.X i)^2 = params a b :=
    ⟨_, square_eq a ha i⟩
  obtain ⟨c, he⟩ := squarefree_expansion (q a) (params a) hc hs p
  have eval : liftPoint a (q a p) = 0 := RingHom.mem_ker.mp hp
  rw [he, map_sum] at eval
  have hec (b) : liftPoint a (params a b) = toExt b :=
    DFunLike.congr_fun (lift_params a ha) b
  have hex (i) : liftPoint a (q a (MvPolynomial.X i)) = root (a i) := lift_coord a i
  simp only [map_mul, map_prod, hec, hex] at eval
  have hz := six_generic_roots a ha (fun i => root (a i))
    (fun i => by rw [root_sq, toExt, RingHom.comp_apply, embed_lin])
    (fun t => embed (c t)) eval
  have hz' (t) : c t = 0 := embed_injective (by rw [hz, map_zero])
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q a p = 0
  rw [he]
  simp [hz']

#print axioms prime
end
end Erdos887.Surface
end

/-! ## BaseChange.lean -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open scoped TensorProduct
namespace Erdos887
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable (a : Fin 6 → ℚ) (K : Type) [Field K] [Algebra ℚ K]

def baseEquiv : (rationalRing a ⊗[ℚ] K) ≃+* Surface.A (algebraMap ℚ K ∘ a) := by
  let R := MvPolynomial (Fin 6) ℚ
  let I := (integralIdeal a).map (algebraMap _ (MvPolynomial (Fin 6) ℚ))
  let e := (MvPolynomial.algebraTensorAlgEquiv (σ := Fin 6) ℚ K).toRingEquiv
  refine (Algebra.TensorProduct.comm ℚ (rationalRing a) K).toRingEquiv.trans
    ((Algebra.TensorProduct.tensorQuotientEquiv (R := ℚ) K R K I).toRingEquiv.trans
      (Ideal.quotientEquiv _ _ e ?_))
  let m : R →+* K ⊗[ℚ] R := Algebra.TensorProduct.includeRight.toRingHom
  change Surface.ideal _ = Ideal.map e.toRingHom (Ideal.map m I)
  rw [Ideal.map_map]
  have he : e.toRingHom.comp m = MvPolynomial.map (algebraMap ℚ K) := by
    apply RingHom.ext
    intro p
    change MvPolynomial.algebraTensorAlgEquiv ℚ K (1 ⊗ₜ[ℚ] p) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  rw [he, show I = equations a from rational_equations a]
  unfold equations Surface.ideal
  rw [Ideal.map_span, ← Set.range_comp]
  congr 2
  funext i
  simp [Surface.eqn, quadric]

theorem affine_integral (ha : Function.Injective a) [CharZero K] :
    AlgebraicGeometry.IsIntegral (pullback (spMap (algebraMap ℚ (rationalRing a)))
      (spMap (algebraMap ℚ K))) := by
  let b := algebraMap ℚ K ∘ a
  have : IsDomain (Surface.A b) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr (Surface.prime b ((algebraMap ℚ K).injective.comp ha))
  let e := Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (R := rationalRing a ⊗[ℚ] K) (S := Surface.A b) (baseEquiv a K)).op
  exact AlgebraicGeometry.IsIntegral.of_isIso (h := (affine_isIntegral_iff (CommRingCat.of (Surface.A b))).mpr this)
    (e.hom ≫ (pullbackSpecIso ℚ (rationalRing a) K).inv)

theorem chart_integral (ha : Function.Injective a) :
    GeometricallyIntegral (spMap (algebraMap ℚ (rationalRing a))) := by
  constructor
  intro L hL y Z f g h
  let F := Scheme.Spec
  let i : (Opposite.op (CommRingCat.of L)) ⟶ (Opposite.op (CommRingCat.of ℚ)) :=
    F.preimage y
  let φ : ℚ →+* L := i.unop.hom
  let : Algebra ℚ L := φ.toAlgebra
  have : CharZero L := charZero_of_injective_ringHom φ.injective
  have hy : y = spMap (algebraMap ℚ L) := unique_to_rat _ _
  rw [hy] at h
  have := affine_integral a L ha
  exact AlgebraicGeometry.IsIntegral.of_isIso h.isoPullback.inv

-- Adapted from the private ker_toImage lemma in openai/math, 0a7d702,
-- OAI/NumberTheory/Transcendence/Geo/Blowup/Proper.lean.
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.IdealSheafData in
private lemma ker_toImage {X Y : Scheme.{0}} (f : X ⟶ Y) : f.toImage.ker = ⊥ := by
  have ke : f.imageι.ker = f.ker := f.ker.ker_subschemeι
  let i := f.toImage.imageι
  have le : (i ≫ f.imageι).ker ≤ f.imageι.ker := by
    rw [ke]
    have e : f.toImage.toImage ≫ i ≫ f.imageι = f := by simp [i]
    exact (map_bot _).ge.trans (((map_gc _).monotone_u bot_le).trans
      ((Hom.ker_comp _ _).ge.trans (congrArg Hom.ker e).le))
  let a := IsClosedImmersion.lift _ _ le
  have e : a ≫ i = 𝟙 _ := by
    rw [← cancel_mono f.imageι, Category.assoc, Category.id_comp]
    exact IsClosedImmersion.lift_fac ..
  apply le_bot_iff.mp
  have ei : i.ker = f.toImage.ker := f.toImage.ker.ker_subschemeι
  rw [← ei, ← map_bot i]
  exact ((map_gc _).monotone_u bot_le).trans
    ((Hom.ker_comp a i).ge.trans (by rw [e, ← map_bot, IdealSheafData.map_id]))


theorem integral_of_dominant {U V : Scheme.{0}} (f : U ⟶ V)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    [AlgebraicGeometry.IsIntegral U] : AlgebraicGeometry.IsIntegral V := by
  have := IsSchemeTheoreticallyDominant.isReduced f
  have ir : IrreducibleSpace V := by
    rw [irreducibleSpace_def]
    have h := (IrreducibleSpace.isIrreducible_univ U).image f f.continuous.continuousOn
    rw [Set.image_univ] at h
    change IsIrreducible (Set.univ : Set V)
    rw [← f.denseRange.closure_range]
    exact h.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem surface_integral (ha : Function.Injective a) :
    GeometricallyIntegral (projection a) := by
  constructor
  intro L hL y Z f g h
  let i := (affineEmbedding a).toImage
  have : IsSchemeTheoreticallyDominant i := ⟨ker_toImage _⟩
  have : Flat y := by unfold sp at *; infer_instance
  have : Flat f := MorphismProperty.of_isPullback h.flip ‹Flat y›
  have sq := (IsPullback.of_hasPullback i f).paste_vert h
  have he : i ≫ projection a = spMap (algebraMap ℚ (rationalRing a)) := unique_to_rat _ _
  rw [he] at sq
  have := (chart_integral a ha).geometrically_isIntegral y _ _ sq
  exact integral_of_dominant (pullback.snd i f)

#print axioms chart_integral
#print axioms surface_integral
end
end Erdos887
end

/-! ## GeometricCriterion.lean -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Erdos887Bridge
namespace Erdos887
noncomputable section

variable (a : Fin 6 → ℚ)

def onLine (t : ℚ) : rationalRing a →+* ℚ := by
  apply Ideal.Quotient.lift _ (MvPolynomial.eval fun i => t+a i)
  have he : equations a ≤ RingHom.ker (MvPolynomial.eval fun i => t+a i) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [quadric, map_add, map_sub, map_mul, MvPolynomial.eval_C,
      map_pow, MvPolynomial.eval_X]
    ring1
  intro p hp
  rw [rational_equations] at hp
  exact RingHom.mem_ker.mp (he hp)

theorem line_injective (z : sp ℚ) :
    Function.Injective (fun t => spMap (onLine a t) z) := by
  intro t u he
  let p : rationalRing a := Ideal.Quotient.mk _ (MvPolynomial.X 0 - MvPolynomial.C (t+a 0))
  let w : PrimeSpectrum ℚ := z
  have eval (v : ℚ) : onLine a v p = v-t := by
    unfold onLine p
    rw [Ideal.Quotient.lift_mk, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    ring1
  have ht : p ∈ (show PrimeSpectrum (rationalRing a) from spMap (onLine a t) z).asIdeal := by
    change onLine a t p ∈ w.asIdeal
    rw [eval, sub_self]
    exact w.asIdeal.zero_mem
  change spMap (onLine a t) z = spMap (onLine a u) z at he
  rw [he] at ht
  change onLine a u p ∈ w.asIdeal at ht
  rw [eval, Ideal.eq_bot_of_prime (I := w.asIdeal), Ideal.mem_bot] at ht
  exact (sub_eq_zero.mp ht).symm

abbrev barSurface := pullback (projection a) (barMap ℚ)
abbrev barBoundary := proj (projection a) ⁻¹' boundary a
abbrev barBad := degeneracy a (projection a) (boundary a) (boundary_closed a) (surfaceChart a)

theorem proj_surj : Function.Surjective (proj (projection a)) := by
  have : Surjective (barMap ℚ) := ⟨Function.surjective_to_subsingleton _⟩
  exact (proj (projection a)).surjective

theorem positive_dim (ha : Function.Injective a) :
    0 < topologicalKrullDim (barSurface a) := by
  have := surface_integral a ha
  have hi : AlgebraicGeometry.IsIntegral (barSurface a) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (geom (projection a))
  apply (nontrivial_iff_topologicalKrullDim_pos _).mp
  have h : Nontrivial (surface a) := by
    let z : sp ℚ := (inferInstance : Nonempty (PrimeSpectrum ℚ)).some
    exact ((affineEmbedding a).toImage.isOpenEmbedding.injective.comp (line_injective a z)).nontrivial
  exact (proj_surj a).nontrivial

/-- One geometric obligation on the explicit surface. This quantifies over
the surface itself as well as positive-dimensional proper subvarieties. -/
def LogCriterion : Prop :=
  ∀ (Y : Scheme.{0}) (i : Y ⟶ barSurface a),
    IsPositiveDimensionalSubvariety i →
    ¬ Set.range i ⊆ barBoundary a ∪ barBad a →
    GeneralType (i ≫ geom (projection a)) (i ⁻¹' barBoundary a)

theorem meets_good (ha : Function.Injective a) (p : ↥(sixSquareSet a)) :
    ¬ Set.range (𝟙 (barSurface a)) ⊆ barBoundary a ∪ barBad a := by
  let z : sp ℚ := (inferInstance : Nonempty (PrimeSpectrum ℚ)).some
  let y := sectionBC (encode a ha p) (spMap (algebraMap ℤ ℚ)) z
  let f := (genericFibre a).hom ≫ (surfaceChart a).hom ≫
    (boundaryOpen (boundary a) (boundary_closed a)).ι
  obtain ⟨u, hu⟩ := proj_surj a (f y)
  intro h
  have hm : u ∈ barBoundary a ∪ barBad a := h ⟨u, rfl⟩
  rcases hm with hb | hd
  · have hb' : f y ∈ boundary a := hu ▸ (show proj (projection a) u ∈ boundary a from hb)
    exact ((surfaceChart a).hom ((genericFibre a).hom y)).property hb'
  · obtain ⟨w, hw, hw'⟩ := hd
    have same : w = y := f.isOpenEmbedding.injective (hw'.trans hu)
    subst w
    exact avoids a ha p ⟨z, rfl⟩ hw

theorem finite_of_log (bl : StrongBombieriLang) (ha : Function.Injective a)
    (log : LogCriterion a) : (sixSquareSet a).Finite := by
  rcases (sixSquareSet a).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h]; exact Set.finite_empty
  have hi := surface_integral a ha
  have hbar : AlgebraicGeometry.IsIntegral (barSurface a) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (geom (projection a))
  have pair : Pair (projection a) (boundary a) := by
    have h := log _ (𝟙 (barSurface a)) ⟨hbar, inferInstance, positive_dim a ha⟩
      (meets_good a ha ⟨p, hp⟩)
    rw [Category.id_comp] at h
    exact h
  exact finite_of_compactification bl ha
    ⟨surface a, projection a, boundary a, boundary_closed a, surfaceChart a, hi,
      projection_projective a, boundary_proper a, pair, containment_of_generalType _ _ _ log⟩

#print axioms positive_dim
#print axioms finite_of_log
end
end Erdos887
end

/-! ## Boundary.lean -/
section
/-! Bigness of the reduced boundary on resolutions with an affine open below. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
namespace Erdos887
noncomputable section
variable {Y V : Scheme.{0}}

/-- If a section cuts out the inverse image of the complement of an
affine open, a power has a section with a nonempty affine unit open.
Shrink downstairs to a principal open where the birational map is an
isomorphism, then extend the defining function upstairs. -/
theorem big_over_affine [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral V]
    [CompactSpace V] [QuasiSeparatedSpace V]
    {f : V ⟶ Y} [IsSeparated f] (hb : Birat f)
    {U : Y.Opens} (hu : IsAffineOpen U) (hne : genericPoint Y ∈ U)
    {L : V.Line} {s : V.Raw} (hs : L.Reg s) (hunit : V.unitOpen s = f ⁻¹ᵁ U) :
    Big L := by
  obtain ⟨b, hi, hx⟩ := hu.exists_basicOpen_le
    (⟨genericPoint Y, hb.genericPoint_mem_isoLocus⟩ : isoLocus f) hne
  have : IsIso (f ∣_ Y.basicOpen b) := isIso_restrict_iff.mpr hi
  have aff : IsAffineOpen (f ⁻¹ᵁ Y.basicOpen b) :=
    IsAffine.of_isIso (f ∣_ Y.basicOpen b) (h := hu.basicOpen b)
  have := hb.isDominant
  obtain ⟨v, hv⟩ := f.denseRange.exists_mem_open (Y.basicOpen b).isOpen ⟨_, hx⟩
  let c := f.app U b
  have hc : V.RegOn (V.unitOpen s) (V.rawOf _ c) := by
    rw [hunit]
    exact V.regOn_rawOf _ c
  obtain ⟨n, hn, w, hw, _, e⟩ :=
    ((eventually_gt_atTop 0).and (hs.eventually_extend_func hc)).exists
  rw [hunit, Scheme.unitOpen_rawOf, inf_eq_right.mpr (V.basicOpen_le c),
    show V.basicOpen c = f ⁻¹ᵁ Y.basicOpen b from (Scheme.preimage_basicOpen f b).symm] at e
  refine ⟨n, hn, w, hw, ⟨v, hw.mem_unitOpen.mp ?_⟩, ?_⟩
  · rw [e]; exact hv
  · rw [e]; exact aff

variable {k : Type} [Field k] {π : Y ⟶ Sp k} {D : Set Y} {f : V ⟶ Y}

theorem big_boundary [AlgebraicGeometry.IsIntegral Y] [IsProjective π]
    (hd : IsClosed D) (hne : D ≠ Set.univ)
    (hu : IsAffineOpen (⟨Dᶜ, hd.isOpen_compl⟩ : Y.Opens))
    (hr : Resolves π D f) : Big (boundaryLine (f ⁻¹' D)) := by
  have := hr.integral
  have := hr.projective
  have := IsProjective.isProper (f ≫ π)
  have := IsProjective.isProper π
  have : IsSeparated f := IsSeparated.of_comp f π
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (f ≫ π)
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated (f ≫ π)
  have hcart := hr.snc.isCartier
  have hgen : genericPoint Y ∈ Dᶜ := by
    obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hne
    exact (genericPoint_specializes x).mem_open hd.isOpen_compl hx
  apply big_over_affine hr.birat hu hgen (cuts_boundary hcart).reg
  ext x
  change x ∈ V.unitOpen (boundarySection (f ⁻¹' D)) ↔ x ∉ f ⁻¹' D
  rw [(cuts_boundary hcart).reg.mem_unitOpen, isUnit_boundarySection hr.snc.isClosed hcart]

theorem general_of_quadratic [CharZero k] [AlgebraicGeometry.IsIntegral Y] [IsProjective π]
    (hd : IsClosed D) (hne : D ≠ Set.univ)
    (hu : IsAffineOpen (⟨Dᶜ, hd.isOpen_compl⟩ : Y.Opens))
    (forms : ∀ (V : Scheme.{0}) (f : V ⟶ Y), Resolves π D f →
      Eff (canonical (f ≫ π)^2 * boundaryLine (f ⁻¹' D))) :
    OAI.NumberTheory.Vojta.GeneralType π D := by
  obtain ⟨V, f, hr, _⟩ := exists_resolves_projective π hd hne
  apply (OAI.NumberTheory.Vojta.Comparison.generalType_iff π hd).mpr
  refine ⟨V, f, hr, ?_⟩
  have := hr.integral
  have h := (big_boundary hd hne hu hr).mul_eff (forms V f hr)
  apply Big.of_pow (n := 2) _ (by decide)
  unfold logCanonical
  rw [mul_pow, pow_two (boundaryLine _), ← mul_assoc, mul_comm _ (boundaryLine _)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Erdos887Bridge
variable (a : Fin 6 → ℚ)

/-- A single nonzero section of twice the canonical bundle with at most a
simple pole along the reduced boundary suffices on each log resolution. -/
def QuadraticForms : Prop :=
  ∀ (Y : Scheme.{0}) (i : Y ⟶ barSurface a),
    IsPositiveDimensionalSubvariety i →
    ¬ Set.range i ⊆ barBoundary a ∪ barBad a →
    ∀ (V : Scheme.{0}) (f : V ⟶ Y),
      Resolves (i ≫ geom (projection a)) (i ⁻¹' barBoundary a) f →
      Eff (canonical (f ≫ i ≫ geom (projection a))^2 *
        boundaryLine (f ⁻¹' (i ⁻¹' barBoundary a)))

theorem log_of_forms (forms : QuadraticForms a) : LogCriterion a := by
  intro Y i hi hm
  obtain ⟨hY, hcl, hdim⟩ := hi
  have hπ := (Comparison.projective_iff _).mp (projection_projective a)
  have hg : IsProjective (geom (projection a)) := by unfold OAI.NumberTheory.Vojta.geom; infer_instance
  have : IsProjective i := IsProjective.of_isClosedImmersion i
  have hp : IsProjective (i ≫ geom (projection a)) := by infer_instance
  have hd := ((boundary_closed a).preimage (proj (projection a)).continuous).preimage i.continuous
  have ne : i ⁻¹' barBoundary a ≠ Set.univ := by
    intro he
    apply hm
    rintro _ ⟨y, rfl⟩
    exact Or.inl (show y ∈ i ⁻¹' barBoundary a by rw [he]; trivial)
  have ha : IsAffineOpen (boundaryOpen (boundary a) (boundary_closed a)) :=
    IsAffine.of_isIso (surfaceChart a).inv
  have af : IsAffineHom (proj (projection a)) := by
    have h : IsAffineHom (OAI.NumberTheory.Vojta.barMap ℚ) := by unfold OAI.NumberTheory.Vojta.barMap spMap; infer_instance
    exact isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _).flip h
  exact general_of_quadratic hd ne ((ha.preimage (proj (projection a))).preimage i)
    (forms Y i ⟨hY, hcl, hdim⟩ hm)

#print axioms big_boundary
#print axioms log_of_forms
end
end Erdos887
end

/-! ## Erdos887/Differential.lean -/
section
/-! A two-coordinate formula for the differential in L46. -/
namespace Erdos887
section
variable {K : Type*} [Field K] [CharZero K]

def omegaCoeff (s h ds dh : K) := dh^2 - 4*s*ds*dh + 4*h*ds^2

theorem pair_formula {s h a b x y ds dh dx dy : K}
    (hx : x^2 = a^2 + 2*s*a + h) (hy : y^2 = b^2 + 2*s*b + h)
    (hdx : 2*x*dx = 2*a*ds + dh) (hdy : 2*y*dy = 2*b*ds + dh) :
    (a-b)^2 * omegaCoeff s h ds dh =
      4*x*y*((y*dx-x*dy)*(x*dx-y*dy) + (a-b)^2*dx*dy) := by
  have shift : omegaCoeff s h ds dh =
      4*(x^2*dx^2 - 2*(s+a)*x*dx*ds + x^2*ds^2) := by
    unfold omegaCoeff
    rw [show dh = 2*x*dx - 2*a*ds by linear_combination -hdx]
    linear_combination -4*ds^2 * hx
  have diff : (a-b)*ds = x*dx-y*dy := by
    linear_combination -hdx / 2 + hdy / 2
  have sums : 2*(s+a)*(a-b) = x^2-y^2+(a-b)^2 := by
    linear_combination -hx + hy
  calc
    _ = 4*((a-b)^2*x^2*dx^2 - (2*(s+a)*(a-b))*x*dx*((a-b)*ds) +
        x^2*((a-b)*ds)^2) := by rw [shift]; ring1
    _ = _ := by rw [diff, sums]; ring1

/-- After multiplying by z^5 the numerator uses only homogeneous coordinates
and their derivatives. This also covers simultaneous zeros of X and Y. -/
theorem homogeneous_formula {s h a b x y ds dh dx dy : K}
    (hx : x^2 = a^2 + 2*s*a + h) (hy : y^2 = b^2 + 2*s*b + h)
    (hdx : 2*x*dx = 2*a*ds + dh) (hdy : 2*y*dy = 2*b*ds + dh)
    (z dz : K) :
    let X := z*x
    let Y := z*y
    let dX := dz*x+z*dx
    let dY := dz*y+z*dy
    z^5*(a-b)^2*omegaCoeff s h ds dh =
      4*x*y*((Y*dX-X*dY)*(X*(z*dX-X*dz)-Y*(z*dY-Y*dz)) + z*(a-b)^2*(z*dX-X*dz)*(z*dY-Y*dz)) := by
  dsimp only
  rw [mul_assoc, pair_formula hx hy hdx hdy]
  ring1

/-- Local logarithmic calculation. X,Y are homogeneous lifts. In a local
parameter t one takes m = t dz/z, which is regular even at the boundary.
The other four homogeneous coordinates have product P, a local unit. -/
theorem log_regular (R : Subring K)
    {s h a b x y ds dh dx dy : K}
    (hx : x^2 = a^2 + 2*s*a + h) (hy : y^2 = b^2 + 2*s*b + h)
    (hdx : 2*x*dx = 2*a*ds + dh) (hdy : 2*y*dy = 2*b*ds + dh)
    (hnx : x ≠ 0) (hny : y ≠ 0) (hab : a ≠ b)
    {z dz t m P : K} (hm : t*dz = z*m)
    (ht : t ∈ R) (hr : m ∈ R) (hrz : z ∈ R) (hrdz : dz ∈ R)
    (hrx : z*x ∈ R) (hry : z*y ∈ R)
    (hrdx : dz*x+z*dx ∈ R) (hrdy : dz*y+z*dy ∈ R)
    (hu : (a-b)⁻¹ ∈ R) (hp : P⁻¹ ∈ R) :
    t * z^4 * omegaCoeff s h ds dh / (x*y*P) ∈ R := by
  let X := z*x
  let Y := z*y
  let A := dz*x+z*dx
  let B := dz*y+z*dy
  let L := (Y*A-X*B) * (t*(X*A-Y*B)-(X^2-Y^2)*m)
  let N := t*(z*A-X*dz)*(z*B-Y*dz)
  have hl : L ∈ R := R.mul_mem
    (R.sub_mem (R.mul_mem hry hrdx) (R.mul_mem hrx hrdy))
    (R.sub_mem (R.mul_mem ht (R.sub_mem (R.mul_mem hrx hrdx) (R.mul_mem hry hrdy)))
      (R.mul_mem (R.sub_mem (R.pow_mem hrx 2) (R.pow_mem hry 2)) hr))
  have hn : N ∈ R := R.mul_mem
    (R.mul_mem ht (R.sub_mem (R.mul_mem hrz hrdx) (R.mul_mem hrx hrdz)))
    (R.sub_mem (R.mul_mem hrz hrdy) (R.mul_mem hry hrdz))
  have he : t*z^4*((y*dx-x*dy)*(x*dx-y*dy)) = L := by
    unfold L X Y A B
    linear_combination -(z^3 * (y*dx-x*dy) * (x^2-y^2)) * hm
  have he' : t*z^4*dx*dy = N := by unfold N X Y A B; ring1
  have hdiv : t * z^4 * omegaCoeff s h ds dh / (x*y*P) =
      4*(L*((a-b)⁻¹)^2 + N)*P⁻¹ := by
    rw [div_eq_mul_inv, mul_inv, ← he, ← he']
    have h₁ := pair_formula hx hy hdx hdy
    have h₂ : omegaCoeff s h ds dh =
        4*x*y*((y*dx-x*dy)*(x*dx-y*dy)+(a-b)^2*dx*dy)*((a-b)⁻¹)^2 := by
      rw [← h₁, inv_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hab)),
        one_mul]
    rw [h₂]
    have hi : (a-b)^2*((a-b)⁻¹)^2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (sub_ne_zero.mpr hab), one_pow]
    have hi' := mul_inv_cancel₀ (mul_ne_zero hnx hny)
    generalize (x*y)⁻¹ = r at *
    linear_combination
      4*t*z^4*P⁻¹*(((y*dx-x*dy)*(x*dx-y*dy)+(a-b)^2*dx*dy)*((a-b)⁻¹)^2)*hi' +
      4*t*z^4*P⁻¹*dx*dy*hi
  rw [hdiv]
  exact R.mul_mem (R.mul_mem (by simp)
    (R.add_mem (R.mul_mem hl (R.pow_mem hu 2)) hn)) hp

variable {k : Type*} [Field k] [Algebra k K] (D : Derivation k K K)

/-- In the nonconstant case no quadratic field extension is needed to
handle a vanishing differential. The square root is Du / (2 Ds). -/
theorem vanishing_case {s h : K} (hu : s^2-h ≠ 0) (hs : D s ≠ 0)
    (ho : omegaCoeff s h (D s) (D h) = 0) :
    ∃ c : K, D c = 0 ∧ h = 2*c*s-c^2 := by
  let v := D (s^2-h) / (2*D s)
  have dn : 2*D s ≠ 0 := mul_ne_zero (by norm_num) hs
  have dv : D (s^2-h) = v*(2*D s) := (div_mul_cancel₀ _ dn).symm
  have vs : v^2 = s^2-h := by
    apply mul_right_cancel₀ (pow_ne_zero 2 dn)
    rw [← mul_pow, ← dv]
    have ds : D (s^2-h) = 2*s*D s-D h := by
      rw [map_sub, pow_two, D.leibniz, smul_eq_mul]
      ring1
    rw [ds]
    unfold omegaCoeff at ho
    linear_combination ho
  have vn : v ≠ 0 := by
    intro hz
    exact hu (by rw [← vs, hz]; ring1)
  have de : D v = D s := by
    have e := congrArg D vs
    rw [dv, pow_two, D.leibniz, smul_eq_mul] at e
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : K) ≠ 0) vn)
    linear_combination e
  refine ⟨s-v, by rw [map_sub, de, sub_self], ?_⟩
  linear_combination vs
end
#print axioms homogeneous_formula
#print axioms log_regular
#print axioms vanishing_case
end Erdos887
end

/-! ## CurveForms.lean -/
section
/-! Quadratic sections on smooth curves in the nonvanishing case. -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
namespace Erdos887
noncomputable section
variable {k : Type} [Field k] {V : Scheme} [AlgebraicGeometry.IsIntegral V]
  {π : V ⟶ Sp k} {D : Set V}

def curveD (h : SmoothN π 1) (u : V.Fn) := h.genericVolume (fun _ => u)

lemma curveDerivation (h : SmoothN π 1) :
    letI := π.spFn.toAlgebra
    ∃ δ : Derivation k V.Fn V.Fn, ∀ u, δ u = curveD h u := by
  let := π.spFn.toAlgebra
  obtain ⟨b,c,_,e⟩ := h.genericVolume_det
  refine ⟨c • Derivation.llcomp (b.coord 0) (KaehlerDifferential.D k V.Fn), fun u => ?_⟩
  rw [curveD, e, Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply]
  rfl

lemma curveLocal (h : SmoothN π 1) (p : V) (z : V.Os p) :
    (canonical π).coeff p * curveD h (V.toFn p z) =
      V.toFn p (h.volume p (fun _ => z)) := by
  obtain ⟨s, hs, rfl⟩ := V.exists_regAt z
  have hv : (canonical π).RegAt p (fun y => h.volume y (fun _ => s y)) :=
    h.cot.regAt_volume fun _ => cotangent.regAt_dx π hs
  rw [hs.toFn]
  exact hv.toFn.symm

lemma curveMem (h : SmoothN π 1) (p : V) {z : V.Fn} (hz : z ∈ V.fnLocal p) :
    (canonical π).coeff p * curveD h z ∈ V.fnLocal p := by
  obtain ⟨w,rfl⟩ := hz
  rw [curveLocal]
  exact V.toFn_mem _ _

open logCotangent in
lemma logMem (h : SNCN π D 1) (p : V) (m : MonoidAt D p) :
    ∃ r ∈ V.fnLocal p, V.toFn p (boundarySection D p) *
      ((canonical π).coeff p * curveD h.dim (V.toFn p (α D p m))) =
      V.toFn p (α D p m) * r := by
  have hd := (h.associated_volume p (α D p ∘ fun _ => m)).symm.dvd
  rw [h.volume_dlog] at hd
  simp only [Fin.prod_univ_one] at hd
  obtain ⟨w,hw⟩ := dvd_trans (dvd_mul_right _ _) hd
  refine ⟨_, V.toFn_mem p w, ?_⟩
  rw [curveLocal, ← map_mul, ← map_mul]
  exact congrArg (V.toFn p) hw

open logCotangent in
def CurveCharts (D : Set V) (x : Fin 6 → V.Fn) : Prop :=
  ∀ p : V, IsDiscreteValuationRing (V.Os p) → ∃ (m : MonoidAt D p) (i j : Fin 6) (P : V.Fn),
    let z := V.toFn p (α D p m)
    z ≠ 0 ∧ i ≠ j ∧ z*x i ∈ V.fnLocal p ∧ z*x j ∈ V.fnLocal p ∧
    P⁻¹ ∈ V.fnLocal p ∧ x i*x j*P = z^4 * ∏ l, x l

set_option maxHeartbeats 800000 in
theorem curveForms [CharZero k] (h : SNCN π D 1) (a : Fin 6 → k)
    (ha : Function.Injective a) (x : Fin 6 → V.Fn) (s u : V.Fn)
    (eq : ∀ i, x i ^ 2 = π.spFn (a i)^2 + 2*s*π.spFn (a i) + u)
    (nx : ∀ i, x i ≠ 0)
    (no : omegaCoeff s u (curveD h.dim s) (curveD h.dim u) ≠ 0)
    (charts : CurveCharts D x) :
    Eff (canonical π ^ 2 * boundaryLine D) := by
  let := π.spFn.toAlgebra
  have : CharZero V.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨δ, e⟩ := curveDerivation h.dim
  simp_rw [← e] at no
  have nb : V.atGen (boundarySection D) ≠ 0 :=
    nonZeroDivisors.ne_zero ((cuts_boundary h.snc.isCartier).regular h.snc.isCartier (genericPoint V))
  have np : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nx i)
  have := h.dim.smooth
  refine (eff_iff_dvr π).mpr ⟨V.atGen (boundarySection D) *
    omegaCoeff s u (δ s) (δ u) / (∏ i, x i), div_ne_zero (mul_ne_zero nb no) np, ?_⟩
  intro p hpD
  obtain ⟨m,i,j,P,hz,hij,hi,hj,hP,hprod⟩ := charts p hpD
  let z := V.toFn p (logCotangent.α D p m)
  let c := (canonical π).coeff p
  have de (l : Fin 6) : 2*x l*(c*δ (x l)) = 2*π.spFn (a l)*(c*δ s) + c*δ u := by
    have da : δ (π.spFn (a l)) = 0 := δ.map_algebraMap (a l)
    have E := congrArg δ (eq l)
    simp only [pow_two, map_add, Derivation.leibniz, da, smul_eq_mul, show δ 2 = 0 by simpa only [map_ofNat] using δ.map_algebraMap (2 : k)] at E
    linear_combination c * E
  have loc {w : V.Fn} (hw : w ∈ V.fnLocal p) : c*δ w ∈ V.fnLocal p := by
    rw [e]; exact curveMem _ p hw
  have mul {w : V.Fn} (hw : z*w ∈ V.fnLocal p) :
      c*δ z*w + z*(c*δ w) ∈ V.fnLocal p := by
    convert loc hw using 1
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨r, hr, hm⟩ := logMem h p m
  rw [← e] at hm
  have inv : (π.spFn (a i) - π.spFn (a j))⁻¹ ∈ V.fnLocal p := by
    rw [← map_sub, ← map_inv₀]; exact π.spFn_mem _ _
  have reg := log_regular (V.fnLocal p) (eq i) (eq j) (de i) (de j) (nx i) (nx j)
    (π.spFn.injective.ne (ha.ne hij)) hm (V.toFn_mem _ _) hr (V.toFn_mem _ _)
    (loc (V.toFn_mem _ _)) hi hj (mul hi) (mul hj) inv hP
  rw [hprod, (cuts_boundary h.snc.isCartier).reg p |>.toFn] at reg
  unfold LineBundle.Regular
  rw [LineBundle.coeff_mul, LineBundle.coeff_pow]
  convert reg using 1
  unfold omegaCoeff c
  field_simp

#print axioms curveForms
end
end Erdos887
end

/-! ## Exceptional.lean -/
section
/-! A regular differential on a curve with three distinct linear square roots. -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
namespace Erdos887
noncomputable section

private lemma triple_min {K : Type} [Field K] (R : Subring K)
    (val : ∀ t : K, t ∈ R ∨ t⁻¹ ∈ R)
    {x y w : K} (nx : x ≠ 0) (ny : y ≠ 0) (_nw : w ≠ 0) :
    (x/y ∈ R ∧ x/w ∈ R) ∨ (y/x ∈ R ∧ y/w ∈ R) ∨ (w/x ∈ R ∧ w/y ∈ R) := by
  have cmp (a b : K) : a/b ∈ R ∨ b/a ∈ R := by simpa using val (a/b)
  rcases cmp x y with h|h
  · rcases cmp x w with g|g
    · exact .inl ⟨h,g⟩
    exact .inr (.inr ⟨g, by simpa [div_mul_div_cancel₀ nx] using R.mul_mem g h⟩)
  rcases cmp y w with g|g
  · exact .inr (.inl ⟨h,g⟩)
  exact .inr (.inr ⟨by simpa [div_mul_div_cancel₀ ny] using R.mul_mem g h, g⟩)

variable {k : Type} [Field k] [CharZero k] {V : Scheme} [AlgebraicGeometry.IsIntegral V]
  {π : V ⟶ Sp k} {D : Set V}

set_option maxHeartbeats 600000 in
theorem tripleForm (h : SNCN π D 1) (s : V.Fn) (ds : curveD h.dim s ≠ 0)
    (x y w : V.Fn) (A B C a b c : k)
    (ha : a ≠ b) (hb : a ≠ c) (hc : b ≠ c)
    (nx : x ≠ 0) (ny : y ≠ 0) (nw : w ≠ 0)
    (ex : x^2 = π.spFn A*(2*s+π.spFn a))
    (ey : y^2 = π.spFn B*(2*s+π.spFn b))
    (ew : w^2 = π.spFn C*(2*s+π.spFn c)) :
    Eff (canonical π ^ 2 * boundaryLine D) := by
  let := π.spFn.toAlgebra
  have : CharZero V.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨δ, e⟩ := curveDerivation h.dim
  have := h.dim.smooth
  have bd : Eff (boundaryLine D) := eff_iff_regular.mpr ⟨V.atGen (boundarySection D),
    nonZeroDivisors.ne_zero ((cuts_boundary h.snc.isCartier).regular h.snc.isCartier (genericPoint V)),
    fun p => ((cuts_boundary h.snc.isCartier).reg p).regular⟩
  refine Eff.mul (Eff.pow ?_ 2) bd
  rw [← e] at ds
  refine (eff_iff_dvr π).mpr ⟨δ s / (x*y*w), div_ne_zero ds (by exact mul_ne_zero (mul_ne_zero nx ny) nw), ?_⟩
  intro p hp
  let R := V.fnLocal p
  let t := (canonical π).coeff p
  have val (u : V.Fn) : u ∈ R ∨ u⁻¹ ∈ R := ValuationRing.isInteger_or_isInteger (V.Os p) u
  have inv (d : k) : (π.spFn d)⁻¹ ∈ R := by rw [← map_inv₀]; exact π.spFn_mem _ _
  have loc {u : V.Fn} (hu : u ∈ R) : t*δ u ∈ R := by rw [e]; exact curveMem _ p hu
  have main {X Y W : V.Fn} {L M N l m n : k} (h1 : l ≠ m) (h2 : l ≠ n)
      (nX : X ≠ 0) (nY : Y ≠ 0) (nW : W ≠ 0)
      (qX : X^2 = π.spFn L*(2*s+π.spFn l))
      (qY : Y^2 = π.spFn M*(2*s+π.spFn m))
      (qW : W^2 = π.spFn N*(2*s+π.spFn n))
      (ry : X/Y ∈ R) (rw' : X/W ∈ R) : t*(δ s/(X*Y*W)) ∈ R := by
    have nL := left_ne_zero_of_mul (qX ▸ pow_ne_zero 2 nX : π.spFn L*(2*s+π.spFn l) ≠ 0)
    have de : X*δ X = π.spFn L * δ s := by
      have E := congrArg δ qX
      have da (d : k) : δ (π.spFn d) = 0 := δ.map_algebraMap d
      simp only [pow_two, map_add, Derivation.leibniz, da, smul_eq_mul,
        show δ 2 = 0 by simpa only [map_ofNat] using δ.map_algebraMap (2 : k)] at E
      linear_combination E / 2
    have eq : δ s = X*δ X / π.spFn L := by rw [de, mul_div_cancel_left₀ _ nL]
    rw [eq]
    rcases val X with r|r
    · have aux {Z : V.Fn} {J j : k} (hj : l ≠ j) (nz : Z ≠ 0)
          (q : Z^2 = π.spFn J*(2*s+π.spFn j)) (rz : X/Z ∈ R) : Z⁻¹ ∈ R := by
        rcases val Z with u|u
        · have nJ := left_ne_zero_of_mul (q ▸ pow_ne_zero 2 nz : π.spFn J*(2*s+π.spFn j) ≠ 0)
          have ne := sub_ne_zero.mpr (π.spFn.injective.ne hj)
          convert R.mul_mem (R.sub_mem (R.mul_mem (R.mul_mem r rz) (inv L))
            (R.mul_mem u (inv J))) (inv (l-j)) using 1
          rw [map_sub]
          field_simp
          linear_combination -π.spFn J * qX + π.spFn L * q
        exact u
      convert R.mul_mem (R.mul_mem (R.mul_mem (loc r) (inv L)) (aux h1 nY qY ry))
        (aux h2 nW qW rw') using 1
      field_simp
    convert R.mul_mem (R.mul_mem (R.mul_mem (R.neg_mem (loc r)) (inv L)) ry) rw' using 1
    rw [δ.leibniz_inv, smul_eq_mul]
    field_simp
  unfold LineBundle.Regular
  rcases triple_min R val nx ny nw with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact main ha hb nx ny nw ex ey ew i j
  · rw [mul_comm x y]; exact main ha.symm hc ny nx nw ey ex ew i j
  rw [show x*y*w = w*x*y by ring]
  exact main hb.symm hc.symm nw nx ny ew ex ey i j

omit [CharZero k] in
private lemma three_good (a : Fin 6 → k) (ha : Function.Injective a) (c : k) :
    ∃ i j l, a i + c ≠ 0 ∧ a j + c ≠ 0 ∧ a l + c ≠ 0 ∧ i ≠ j ∧ i ≠ l ∧ j ≠ l := by
  have pick (i j : Fin 6) (ne : i ≠ j) : ∃ t, (t = i ∨ t = j) ∧ a t + c ≠ 0 := by
    by_cases h : a i + c = 0
    · exact ⟨j, .inr rfl, fun g => ne (ha (add_right_cancel (h.trans g.symm)))⟩
    exact ⟨i,.inl rfl,h⟩
  obtain ⟨i,hi,ni⟩ := pick 0 1 (by decide)
  obtain ⟨j,hj,nj⟩ := pick 2 3 (by decide)
  obtain ⟨l,hl,nl⟩ := pick 4 5 (by decide)
  exact ⟨i,j,l,ni,nj,nl,by omega,by omega,by omega⟩

theorem allCurveForms (h : SNCN π D 1) (a : Fin 6 → k) (ha : Function.Injective a)
    (x : Fin 6 → V.Fn) (s u : V.Fn)
    (eq : ∀ i, x i ^ 2 = π.spFn (a i)^2 + 2*s*π.spFn (a i) + u)
    (off : s^2-u ≠ 0) (moving : curveD h.dim s ≠ 0 ∨ curveD h.dim u ≠ 0)
    (constants : ∀ v, curveD h.dim v = 0 → ∃ c, π.spFn c = v)
    (charts : (∀ i, x i ≠ 0) → CurveCharts D x) :
    Eff (canonical π ^ 2 * boundaryLine D) := by
  let := π.spFn.toAlgebra
  have : CharZero V.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨δ, e⟩ := curveDerivation h.dim
  simp_rw [← e] at moving constants
  have da (d : k) : δ (π.spFn d) = 0 := δ.map_algebraMap d
  have d2 : δ 2 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2 : k)
  have special (c : k) (hc : u = 2*π.spFn c*s-π.spFn c^2) :
      Eff (canonical π ^ 2 * boundaryLine D) := by
    have ds : δ s ≠ 0 := by
      intro hs
      apply moving.resolve_left (not_not.mpr hs)
      rw [hc]
      simp only [map_sub, pow_two, Derivation.leibniz, da, hs, d2, smul_eq_mul]
      ring
    have q (i) : x i ^ 2 = π.spFn (a i + c)*(2*s+π.spFn (a i-c)) := by
      rw [eq, hc, map_add, map_sub]; ring
    have nz (i) (ni : a i + c ≠ 0) : x i ≠ 0 := by
      intro hx
      have z := q i
      rw [hx, zero_pow (by decide : 2 ≠ 0)] at z
      have w := (mul_eq_zero.mp z.symm).resolve_left ((map_ne_zero_iff π.spFn π.spFn.injective).mpr ni)
      have dw := congrArg δ w
      simp only [map_add, Derivation.leibniz, d2, da, map_zero, smul_eq_mul, mul_zero, add_zero] at dw
      exact ds ((mul_eq_zero.mp dw).resolve_left (by norm_num))
    obtain ⟨i,j,l,ni,nj,nl,ij,il,jl⟩ := three_good a ha c
    exact tripleForm h s (by rw [← e]; exact ds) (x i) (x j) (x l) _ _ _ _ _ _
      (sub_left_injective (b := c) |>.ne (ha.ne ij))
      (sub_left_injective (b := c) |>.ne (ha.ne il))
      (sub_left_injective (b := c) |>.ne (ha.ne jl))
      (nz i ni) (nz j nj) (nz l nl) (q i) (q j) (q l)
  by_cases nx : ∀ i, x i ≠ 0
  · by_cases no : omegaCoeff s u (δ s) (δ u) = 0
    · have ds : δ s ≠ 0 := by
        intro hs
        simp [omegaCoeff, hs] at no
        exact moving.elim (· hs) (· no)
      obtain ⟨v,hv,he⟩ := vanishing_case δ off ds no
      obtain ⟨c,rfl⟩ := constants v hv
      exact special c he
    exact curveForms h a ha x s u eq nx (by simp_rw [← e]; exact no) (charts nx)
  push Not at nx
  obtain ⟨i,hi⟩ := nx
  apply special (-a i)
  rw [map_neg]
  have E := eq i
  rw [hi] at E
  linear_combination -E

#print axioms tripleForm
#print axioms allCurveForms
end
end Erdos887
end

/-! ## SurfaceForms.lean -/
section
/-! Regularity of the two-form on the surface. -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
namespace Erdos887
noncomputable section
variable {k : Type} [Field k] {V : Scheme} [AlgebraicGeometry.IsIntegral V]
  {π : V ⟶ Sp k} {D : Set V}

def area (h : SmoothN π 2) (u v : V.Fn) := h.genericVolume ![u,v]

lemma area_local (h : SmoothN π 2) (p : V) {u v : V.Fn}
    (hu : u ∈ V.fnLocal p) (hv : v ∈ V.fnLocal p) :
    (canonical π).coeff p * area h u v ∈ V.fnLocal p := by
  obtain ⟨U,rfl⟩ := hu
  obtain ⟨W,rfl⟩ := hv
  obtain ⟨s,hs,rfl⟩ := V.exists_regAt U
  obtain ⟨t,ht,rfl⟩ := V.exists_regAt W
  let f : Fin 2 → V.Raw := ![s,t]
  have hf (i) : V.RegAt p (f i) := by fin_cases i; exact hs; exact ht
  have hr : (canonical π).RegAt p (fun y => h.volume y (fun i => f i y)) :=
    h.cot.regAt_volume fun i => cotangent.regAt_dx π (hf i)
  rw [hs.toFn, ht.toFn]
  have e : ![V.atGen s, V.atGen t] = fun i => V.atGen (f i) := by funext i; fin_cases i <;> rfl
  unfold area
  rw [e]
  exact hr.regular

lemma area_det (h : SmoothN π 2) :
    letI := π.spFn.toAlgebra
    ∃ (δ ε : Derivation k V.Fn V.Fn) (c : V.Fn), ∀ u v,
      area h u v = c*(δ u*ε v - δ v*ε u) := by
  let := π.spFn.toAlgebra
  obtain ⟨b,c,_,e⟩ := h.genericVolume_det
  refine ⟨Derivation.llcomp (b.coord 0) (KaehlerDifferential.D k V.Fn),
    Derivation.llcomp (b.coord 1) (KaehlerDifferential.D k V.Fn), c, fun u v => ?_⟩
  rw [area, e, Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply]
  rfl

lemma scaled_area (h : SmoothN π 2) (p : V) {x y z : V.Fn}
    (hz : z ∈ V.fnLocal p) (hx : z*x ∈ V.fnLocal p) (hy : z*y ∈ V.fnLocal p) :
    (canonical π).coeff p * (z^4 * area h x y) ∈ V.fnLocal p := by
  let := π.spFn.toAlgebra
  obtain ⟨δ,ε,c,e⟩ := area_det h
  let R := V.fnLocal p
  convert R.sub_mem (R.sub_mem (R.mul_mem (R.pow_mem hz 2) (area_local h p hx hy))
    (R.mul_mem (R.mul_mem hz hx) (area_local h p hz hy)))
    (R.mul_mem (R.mul_mem hz hy) (area_local h p hx hz)) using 1
  simp only [e, Derivation.leibniz, smul_eq_mul]
  ring

set_option maxHeartbeats 600000 in
theorem surfaceForms [CharZero k] (h : SNCN π D 2) (a : Fin 6 → k)
    (ha : Function.Injective a) (x : Fin 6 → V.Fn) (s u : V.Fn)
    (eq : ∀ i, x i ^ 2 = π.spFn (a i)^2 + 2*s*π.spFn (a i) + u)
    (nx : ∀ i, x i ≠ 0) (na : area h.dim s u ≠ 0) (charts : CurveCharts D x) :
    Eff (canonical π ^ 2 * boundaryLine D) := by
  let := π.spFn.toAlgebra
  have : CharZero V.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨δ,ε,c,e⟩ := area_det h.dim
  have bd : Eff (boundaryLine D) := eff_iff_regular.mpr ⟨V.atGen (boundarySection D),
    nonZeroDivisors.ne_zero ((cuts_boundary h.snc.isCartier).regular h.snc.isCartier (genericPoint V)),
    fun p => ((cuts_boundary h.snc.isCartier).reg p).regular⟩
  refine Eff.mul (Eff.pow ?_ 2) bd
  have np : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nx i)
  have := h.dim.smooth
  refine (eff_iff_dvr π).mpr ⟨area h.dim s u / (∏ i, x i), div_ne_zero na np, ?_⟩
  intro p hpD
  obtain ⟨m,i,j,P,hz,hij,hi,hj,hP,hprod⟩ := charts p hpD
  let z := V.toFn p (logCotangent.α D p m)
  have de (d : Derivation k V.Fn V.Fn) (l : Fin 6) :
      2*x l*d (x l) = 2*π.spFn (a l)*d s + d u := by
    have da : d (π.spFn (a l)) = 0 := d.map_algebraMap (a l)
    have E := congrArg d (eq l)
    simp only [pow_two, map_add, Derivation.leibniz, da, smul_eq_mul,
      show d 2 = 0 by simpa only [map_ofNat] using d.map_algebraMap (2 : k)] at E
    linear_combination E
  have pair : (π.spFn (a i) - π.spFn (a j)) * area h.dim s u =
      2*x i*x j*area h.dim (x i) (x j) := by
    have cross := congrArg₂ (· * ·) (de δ i) (de ε j)
    have other := congrArg₂ (· * ·) (de δ j) (de ε i)
    simp only [e]
    linear_combination -c/2 * cross + c/2 * other
  have ne := sub_ne_zero.mpr (π.spFn.injective.ne (ha.ne hij))
  have inv : (π.spFn (a i) - π.spFn (a j))⁻¹ ∈ V.fnLocal p := by
    rw [← map_sub, ← map_inv₀]; exact π.spFn_mem _ _
  have reg := scaled_area h.dim p (V.toFn_mem p _) hi hj
  let R := V.fnLocal p
  unfold LineBundle.Regular
  have nP : P ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ mul_ne_zero (pow_ne_zero 4 hz) np :
    x i*x j*P ≠ 0)
  convert R.mul_mem (R.mul_mem (R.mul_mem reg inv) hP) (show (2 : V.Fn) ∈ R by simp) using 1
  field_simp
  linear_combination (canonical π).coeff p * P * pair +
    2 * (canonical π).coeff p * area h.dim (x i) (x j) * hprod

#print axioms surfaceForms
end
end Erdos887
end

/-! ## Erdos887/Rank.lean -/
section
/-! Pointwise rank argument for the diagonal complete intersection. -/
namespace Erdos887
variable {K : Type*} [Field K] [CharZero K]
variable {a X : Fin 6 → K} {z S H : K}

def homogeneous (a X : Fin 6 → K) (z S H : K) : Prop :=
  ∀ i, X i ^ 2 = H + 2 * a i * S + (a i)^2 * z^2

omit [CharZero K] in
private theorem two_zeros (q : homogeneous a X z S H) (ha : Function.Injective a)
    {i j : Fin 6} (hij : i ≠ j) (hi : X i = 0) (hj : X j = 0) :
    2*S + (a i + a j)*z^2 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (ha.ne hij))
  have qi := q i
  have qj := q j
  rw [hi] at qi
  rw [hj] at qj
  linear_combination qj - qi

theorem boundary_unique_zero (q : homogeneous a X z S H) (ha : Function.Injective a)
    (hn : ∃ k, X k ≠ 0) (hz : z = 0)
    {i j : Fin 6} (hi : X i = 0) (hj : X j = 0) : i = j := by
  by_contra hij
  have h := two_zeros q ha hij hi hj
  have hs : S = 0 := by rw [hz] at h; simpa using h
  have hH : H = 0 := by simpa [hi, hs, hz] using (q i).symm
  obtain ⟨k, hk⟩ := hn
  exact hk (by simpa [hH, hs, hz] using q k)

theorem at_most_two_zeros (q : homogeneous a X z S H) (ha : Function.Injective a)
    (hn : z ≠ 0 ∨ ∃ k, X k ≠ 0) {i j : Fin 6} (hij : i ≠ j)
    (hi : X i = 0) (hj : X j = 0) (k : Fin 6) (hk : X k = 0) :
    k = i ∨ k = j := by
  by_cases h : k = i
  · exact Or.inl h
  right
  have hz : z ≠ 0 := by
    intro hz
    exact hij (boundary_unique_zero q ha (hn.resolve_left (not_not.mpr hz)) hz hi hj)
  apply ha
  apply mul_right_cancel₀ (pow_ne_zero 2 hz)
  linear_combination two_zeros q ha (Ne.symm h) hi hk - two_zeros q ha hij hi hj

/-- A row dependence of the square-difference Jacobian has zero zeroth and
first moments. The two possible zero coordinates cannot support it. -/
theorem jacobian_independent (q : homogeneous a X z S H) (ha : Function.Injective a)
    (hn : z ≠ 0 ∨ ∃ k, X k ≠ 0) (c : Fin 6 → K)
    (h0 : ∑ i, c i = 0) (h1 : ∑ i, a i * c i = 0)
    (hc : ∀ i, c i * X i = 0) : ∀ i, c i = 0 := by
  intro i
  by_contra hi
  have hxi := (mul_eq_zero.mp (hc i)).resolve_left hi
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ c j ≠ 0 := by
    by_contra! h
    exact hi (by rw [← h0, Finset.sum_eq_single i (fun j _ hji => h j hji)
      (by simp)])
  have hxj := (mul_eq_zero.mp (hc j)).resolve_left hj
  have hw : ∑ k, (a k - a j)*c k = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0, h1, mul_zero, sub_zero]
  have sole (k : Fin 6) (_ : k ∈ Finset.univ) (hki : k ≠ i) : (a k - a j)*c k = 0 := by
    by_cases h : c k = 0
    · rw [h, mul_zero]
    have hkj := (at_most_two_zeros q ha hn hji.symm hxi hxj k
      ((mul_eq_zero.mp (hc k)).resolve_left h)).resolve_left hki
    rw [hkj, sub_self, zero_mul]
  rw [Finset.sum_eq_single i sole (by simp)] at hw
  exact mul_ne_zero (sub_ne_zero.mpr (ha.ne hji.symm)) hi hw

#print axioms jacobian_independent
end Erdos887
end

/-! ## Charts.lean -/
section
/-! Recover the four local units from a projective lift. -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
namespace Erdos887
noncomputable section
variable {k : Type} [Field k] [CharZero k]

private lemma pickPair {a X : Fin 6 → k} {z S H : k}
    (q : homogeneous a X z S H) (ha : Function.Injective a)
    (hn : z ≠ 0 ∨ ∃ l, X l ≠ 0) :
    ∃ i j, i ≠ j ∧ ∀ l, l ≠ i → l ≠ j → X l ≠ 0 := by
  by_cases h : ∃ i, X i = 0
  · obtain ⟨i,hi⟩ := h
    by_cases g : ∃ j, i ≠ j ∧ X j = 0
    · obtain ⟨j,hij,hj⟩ := g
      exact ⟨i,j,hij,fun l u v hl => (at_most_two_zeros q ha hn hij hi hj l hl).elim u v⟩
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨i,j,hj.symm,fun l u _ hl => g ⟨l,u.symm,hl⟩⟩
  exact ⟨0,1,by decide,fun l _ _ hl => h ⟨l,hl⟩⟩

variable {V : Scheme} [AlgebraicGeometry.IsIntegral V] {π : V ⟶ Sp k} {D : Set V}
open logCotangent

def ProjectiveLifts (D : Set V) (x : Fin 6 → V.Fn) : Prop :=
  ∀ p : V, IsDiscreteValuationRing (V.Os p) → ∃ (m : MonoidAt D p) (X : Fin 6 → V.Os p),
    let z := V.toFn p (α D p m)
    z ≠ 0 ∧ (∀ i, V.toFn p (X i) = z*x i) ∧ (IsUnit (α D p m) ∨ ∃ i, IsUnit (X i))

set_option maxHeartbeats 600000 in
theorem charts_of_lifts (a : Fin 6 → k) (ha : Function.Injective a)
    (x : Fin 6 → V.Fn) (s u : V.Fn)
    (eq : ∀ i, x i ^ 2 = π.spFn (a i)^2 + 2*s*π.spFn (a i) + u)
    (lifts : ProjectiveLifts D x) : CurveCharts D x := by
  intro p hpD
  obtain ⟨m,X,hz,hX,unit⟩ := lifts p hpD
  let Z := α D p m
  let z := V.toFn p Z
  let A := π.spOs p
  let r := IsLocalRing.residue (V.Os p)
  have : CharZero (IsLocalRing.ResidueField (V.Os p)) :=
    charZero_of_injective_ringHom (r.comp A).injective
  let T := (X 0^2 - X 1^2 - (A (a 0)^2-A (a 1)^2)*Z^2) * A ((2*(a 0-a 1))⁻¹)
  let H := X 0^2 - 2*A (a 0)*T - A (a 0)^2*Z^2
  have : CharZero V.Fn := charZero_of_injective_ringHom π.spFn.injective
  have et : V.toFn p T = z^2*s := by
    have ne := sub_ne_zero.mpr (π.spFn.injective.ne (ha.ne (show (0 : Fin 6) ≠ 1 by decide)))
    simp only [T, A, map_mul, map_sub, map_pow, hX, Scheme.Hom.toFn_spOs, map_inv₀, map_ofNat]
    change ((z*x 0)^2 - (z*x 1)^2 - _ *z^2)*_ = _
    rw [mul_pow, mul_pow, eq, eq]
    field_simp
    ring
  have eh : V.toFn p H = z^2*u := by
    simp only [H, A, map_sub, map_mul, map_pow, map_ofNat, et, hX, Scheme.Hom.toFn_spOs]
    change (z*x 0)^2 - _ - _ *z^2 = _
    rw [mul_pow, eq]; ring
  have q : homogeneous (r.comp A ∘ a) (r ∘ X) (r Z) (r T) (r H) := by
    intro l
    have E : X l^2 = H+2*A (a l)*T+A (a l)^2*Z^2 := by
      apply V.toFn_injective p
      simp only [A, map_pow, map_add, map_mul, map_ofNat, hX, eh, et, Scheme.Hom.toFn_spOs]
      change (z*x l)^2 = _ + _ *z^2
      rw [mul_pow, eq]; ring
    simpa only [Function.comp_apply, RingHom.comp_apply, map_pow, map_add, map_mul,
      map_ofNat] using congrArg r E
  obtain ⟨i,j,hij,hgood⟩ := pickPair q ((r.comp A).injective.comp ha)
    (unit.imp (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
      (fun ⟨l,hl⟩ => ⟨l,(IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hl⟩))
  let F := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := by simp [hij.symm]
  have cf : F.card = 4 := by
    rw [show F = (Finset.univ.erase i).erase j from rfl, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  refine ⟨m,i,j,∏ l ∈ F, z*x l,hz,hij,?_,?_,?_,?_⟩
  · rw [← hX]; exact V.toFn_mem _ _
  · rw [← hX]; exact V.toFn_mem _ _
  · rw [← Finset.prod_inv_distrib]
    apply Subring.prod_mem
    intro l hl
    obtain ⟨lj,li,_⟩ := show l ≠ j ∧ l ≠ i ∧ l ∈ Finset.univ by simpa only [F,Finset.mem_erase] using hl
    obtain ⟨v,hv⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hgood l li lj)).exists_right_inv
    change (V.toFn p (α D p m)*x l)⁻¹ ∈ V.fnLocal p
    rw [← hX, inv_eq_of_mul_eq_one_right (show V.toFn p (X l)*V.toFn p v = 1 by rw [← map_mul,hv,map_one])]
    exact V.toFn_mem _ _
  rw [Finset.prod_mul_distrib, Finset.prod_const, cf, ← Finset.mul_prod_erase _ x (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ x hj]
  unfold F z Z
  ring

#print axioms charts_of_lifts
end
end Erdos887
end

/-! ## Spanning.lean -/
section
/-! The two parameter differentials span whenever the six roots generate. -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
open scoped KaehlerDifferential
namespace Erdos887
noncomputable section

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K]

lemma spanParameters (a : Fin 6 → k) (x : Fin 6 → K) (s u : K)
    (eq : ∀ i, x i ^ 2 = algebraMap k K (a i)^2 + 2*s*algebraMap k K (a i) + u)
    (gen : IntermediateField.adjoin k (Set.range x) = ⊤) :
    Submodule.span K {KaehlerDifferential.D k K s, KaehlerDifferential.D k K u} = ⊤ := by
  let d := KaehlerDifferential.D k K
  let M := Submodule.span K {d s, d u}
  have hs : d s ∈ M := Submodule.subset_span (by simp)
  have hu : d u ∈ M := Submodule.subset_span (by simp)
  have dx (i : Fin 6) : d (x i) ∈ M := by
    by_cases h : x i = 0
    · rw [h,map_zero]; exact M.zero_mem
    have e := congrArg d (eq i)
    simp only [pow_two, Derivation.leibniz, map_add, Derivation.map_algebraMap,
      show d 2 = 0 by simpa only [map_ofNat] using d.map_algebraMap (2 : k),
      smul_zero, zero_add, add_zero, ← two_smul K] at e
    apply (M.smul_mem_iff h).mp
    apply (M.smul_mem_iff (show (2 : K) ≠ 0 by norm_num)).mp
    rw [e]
    exact M.add_mem (M.smul_mem _ (M.smul_mem _ hs)) hu
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation k K]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  have hv : v ∈ IntermediateField.adjoin k (Set.range x) := by rw [gen]; trivial
  refine IntermediateField.adjoin_induction k (p := fun w _ => d w ∈ M) ?_ ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i,rfl⟩; exact dx i
  · intro c; rw [d.map_algebraMap]; exact M.zero_mem
  · intro a b _ _ h g; rw [map_add]; exact M.add_mem h g
  · intro a _ h; rw [d.leibniz_inv]; exact M.smul_mem _ h
  · intro a b _ _ h g; rw [d.leibniz]; exact M.add_mem (M.smul_mem _ g) (M.smul_mem _ h)
end

variable {k : Type} [Field k] {V : Scheme} [AlgebraicGeometry.IsIntegral V] {π : V ⟶ Sp k}

def SpansParameters (π : V ⟶ Sp k) (s u : V.Fn) : Prop :=
  letI := π.spFn.toAlgebra
  Submodule.span V.Fn {KaehlerDifferential.D k V.Fn s, KaehlerDifferential.D k V.Fn u} = ⊤

lemma dim_bound {n : ℕ} (h : SmoothN π n) {s u : V.Fn} (sp : SpansParameters π s u) :
    n ≤ 2 := by
  let := π.spFn.toAlgebra
  obtain ⟨b,_,_,_⟩ := h.genericVolume_det
  let d := KaehlerDifferential.D k V.Fn
  have e := finrank_range_le_card (R := V.Fn) ![d s,d u]
  change Module.finrank V.Fn (Submodule.span V.Fn (Set.range ![d s,d u])) ≤ _ at e
  rw [Matrix.range_cons_cons_empty, show Submodule.span V.Fn {d s,d u} = ⊤ from sp,
    finrank_top, Module.finrank_eq_card_basis b, Fintype.card_fin, Fintype.card_fin] at e
  exact e

lemma moving_curve (h : SmoothN π 1) {s u : V.Fn} (sp : SpansParameters π s u) :
    curveD h s ≠ 0 ∨ curveD h u ≠ 0 := by
  let := π.spFn.toAlgebra
  obtain ⟨b,c,hc,e⟩ := h.genericVolume_det
  let d := KaehlerDifferential.D k V.Fn
  have zero (v) (hv : curveD h v = 0) : d v = 0 := by
    rw [curveD,e,Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply] at hv
    apply b.ext_elem_iff.mpr
    intro i
    rw [Fin.eq_zero i, b.repr.map_zero]
    exact (mul_eq_zero.mp hv).resolve_left hc.ne_zero
  by_contra! hz
  have he : Submodule.span V.Fn {d s,d u} = ⊤ := sp
  have ne := b.ne_zero 0
  have mem : b 0 ∈ Submodule.span V.Fn {d s,d u} := by rw [he]; trivial
  simp [zero s hz.1, zero u hz.2, ne] at mem

lemma moving_surface (h : SmoothN π 2) {s u : V.Fn} (sp : SpansParameters π s u) :
    area h s u ≠ 0 := by
  let := π.spFn.toAlgebra
  obtain ⟨b,c,hc,e⟩ := h.genericVolume_det
  let d := KaehlerDifferential.D k V.Fn
  have he : Submodule.span V.Fn (Set.range (d ∘ ![s,u])) = ⊤ := by
    rw [show d ∘ ![s,u] = ![d s,d u] by funext i; fin_cases i <;> rfl, Matrix.range_cons_cons_empty]
    exact sp
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank he.ge
    (Module.finrank_eq_card_basis b).symm
  rw [area,e]
  exact mul_ne_zero hc.ne_zero ((b.is_basis_iff_det).mp ⟨hi,he⟩).ne_zero

lemma roots_ne_zero (h : SmoothN π 2) (a : Fin 6 → k) (x : Fin 6 → V.Fn) (s u : V.Fn)
    (eq : ∀ i, x i ^ 2 = π.spFn (a i)^2 + 2*s*π.spFn (a i) + u)
    (na : area h s u ≠ 0) : ∀ i, x i ≠ 0 := by
  let := π.spFn.toAlgebra
  obtain ⟨δ,ε,c,e⟩ := area_det h
  intro i hi
  have E := eq i
  rw [hi, zero_pow (by decide : 2 ≠ 0)] at E
  have de (d : Derivation k V.Fn V.Fn) : d u = -(2*π.spFn (a i)*d s) := by
    have H := congrArg d E
    have da : d (π.spFn (a i)) = 0 := d.map_algebraMap (a i)
    simp only [pow_two, map_add, Derivation.leibniz, da, smul_eq_mul, map_zero,
      show d 2 = 0 by simpa only [map_ofNat] using d.map_algebraMap (2 : k)] at H
    linear_combination -H
  apply na
  rw [e,de,de]
  ring

open OAI.NumberTheory.Vojta
lemma dim_positive {Y : Scheme} [AlgebraicGeometry.IsIntegral Y] {g : Y ⟶ Sp k}
    [IsSeparated g] {B : Set Y} {f : V ⟶ Y} (hr : Resolves g B f)
    (hy : 0 < topologicalKrullDim Y) {n : ℕ} (h : SmoothN (f ≫ g) n) : n ≠ 0 := by
  have := hr.projective
  have := IsProjective.of_comp f g
  have := IsProjective.isProper f
  have := hr.birat.surjective
  have := h.smooth
  have : Nontrivial Y := (nontrivial_iff_topologicalKrullDim_pos Y).mpr hy
  have : Nontrivial V := f.surjective.nontrivial
  have hd := (nontrivial_iff_topologicalKrullDim_pos V).mp this
  obtain ⟨p⟩ := (inferInstance : Nonempty V)
  rw [← (f ≫ g).rdim_eq_dim p, h.rdim] at hd
  rintro rfl
  simp at hd

#print axioms spanParameters
#print axioms dim_positive
end
end Erdos887
end

/-! ## Constants.lean -/
section
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
namespace Erdos887
noncomputable section
variable {k K : Type} [Field k] [Field K]

lemma constants_of_trdeg [Algebra k K] [CharZero k] [IsAlgClosed k]
    (h : Algebra.trdeg k K = 1) (δ : Derivation k K K) (ne : ∃ t, δ t ≠ 0)
    (v : K) (hv : δ v = 0) : ∃ c, algebraMap k K c = v := by
  let L : IntermediateField k K := {
    carrier := {x | δ x = 0}
    zero_mem' := map_zero δ
    one_mem' := by change δ 1 = 0; simpa only [map_one] using δ.map_algebraMap 1
    add_mem' := fun {x y} hx hy => (map_add δ x y).trans (by rw [show δ x = 0 from hx,show δ y = 0 from hy,add_zero])
    mul_mem' := fun {x y} hx hy => (δ.leibniz x y).trans (by rw [show δ x = 0 from hx,show δ y = 0 from hy,smul_zero,smul_zero,add_zero])
    algebraMap_mem' := δ.map_algebraMap
    inv_mem' := fun x hx => (δ.leibniz_inv x).trans (by rw [show δ x = 0 from hx,smul_zero]) }
  have n : Algebra.trdeg L K ≠ 0 := by
    intro hz
    have := trdeg_eq_zero_iff.mp hz
    have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
    have := Algebra.FormallyUnramified.of_isSeparable L K
    let d : Derivation L K K := Derivation.mk' {
      toFun := δ
      map_add' := map_add δ
      map_smul' := fun x y => by
        change δ ((x : K)*y) = (x : K)*δ y
        rw [δ.leibniz, show δ (x : K) = 0 from x.property, smul_zero, add_zero, smul_eq_mul]
    } δ.leibniz
    have : Subsingleton (Derivation L K K) :=
      (KaehlerDifferential.linearMapEquivDerivation L K).surjective.subsingleton
    obtain ⟨t,ht⟩ := ne
    exact ht (show d t = 0 by rw [Subsingleton.elim d 0]; rfl)
  have hz : Algebra.trdeg k L = 0 := by
    by_contra hn
    have le := add_le_add (Cardinal.one_le_iff_ne_zero.mpr hn) (Cardinal.one_le_iff_ne_zero.mpr n)
    rw [trdeg_add_eq,h] at le
    norm_num at le
  have := trdeg_eq_zero_iff.mp hz
  have mem : v ∈ L := hv
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic L] at mem
  exact mem

variable {V : Scheme} [AlgebraicGeometry.IsIntegral V] {π : V ⟶ Sp k}

-- Adapted from the private trdeg proof in openai/math, Geometry/LineBundle/Volume.lean.
lemma curve_trdeg (h : SmoothN π 1) :
    letI := π.spFn.toAlgebra
    Algebra.trdeg k V.Fn = 1 := by
  have := h.smooth
  let := π.spFn.toAlgebra
  let x := genericPoint V
  let r : V.Fn →+* V.residueField x := IsLocalRing.residue (V.Os x)
  have ht : (1 : ℕ∞) = Order.height x := by
    have w := (π.rdim_eq_dim x).trans (Scheme.dim_eq_height (x := x)
      (fun _ => (genericPoint_spec V).specializes trivial))
    rw [h.rdim] at w
    exact_mod_cast w
  have eq : V.ptRes x = V.ptFn.map r := rfl
  rw [π.height_eq_trdeg, eq, Scheme.pt.pt_map, π.pt_ptFn_sp,
    Sp.pt_map, Sp.toRingHom_pt, RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := V.Os x)),
    add_zero] at ht
  have t : Algebra.trdeg k V.Fn = ((1 : ℕ) : Cardinal) := Cardinal.toENat_eq_natCast.mp (by rw [Nat.cast_one]; exact ht.symm)
  simpa using t

lemma curve_constants [CharZero k] [IsAlgClosed k] (h : SmoothN π 1)
    {s u : V.Fn} (sp : SpansParameters π s u) (v : V.Fn) (hv : curveD h v = 0) :
    ∃ c, π.spFn c = v := by
  let := π.spFn.toAlgebra
  obtain ⟨δ,e⟩ := curveDerivation h
  have mv := moving_curve h sp
  simp_rw [← e] at hv mv
  exact constants_of_trdeg (curve_trdeg h) δ (mv.elim (fun hs => ⟨s,hs⟩) (fun hu => ⟨u,hu⟩)) v hv

#print axioms curve_constants
end
end Erdos887
end

/-! ## Normalization.lean -/
section
/-! Normalize affine coordinates only at the discrete valuation rings
needed by the pole criterion. -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
open logCotangent LogSch Filter
namespace Erdos887
noncomputable section

private lemma normalize {K : Type} [Field K] (R : Subring K)
    (val : ∀ t : K, t ∈ R ∨ t⁻¹ ∈ R) (x : Fin 6 → K) (S : Finset (Fin 6)) :
    ∃ z ∈ R, z ≠ 0 ∧ (∀ i ∈ S, z*x i ∈ R) ∧ (z = 1 ∨ ∃ i, z*x i = 1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,R.one_mem,one_ne_zero,by simp,.inl rfl⟩
  | @insert i S _ ih =>
    obtain ⟨z,hz,nz,h,unit⟩ := ih
    rcases val (z*x i) with hi|hi
    · exact ⟨z,hz,nz,fun j hj => (Finset.mem_insert.mp hj).elim
        (fun e => e.symm ▸ hi) (h j),unit⟩
    by_cases hn : z*x i = 0
    · have h0 : z*x i ∈ R := hn.symm ▸ R.zero_mem
      exact ⟨z,hz,nz,fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e.symm ▸ h0) (h j),unit⟩
    refine ⟨(z*x i)⁻¹*z,R.mul_mem hi hz,mul_ne_zero (inv_ne_zero hn) nz,?_,
      .inr ⟨i,by rw [mul_assoc,inv_mul_cancel₀ hn]⟩⟩
    intro j hj
    rw [mul_assoc]
    rcases Finset.mem_insert.mp hj with rfl|g
    · rw [inv_mul_cancel₀ hn]; exact R.one_mem
    exact R.mul_mem hi (h j g)

variable {V : Scheme} [AlgebraicGeometry.IsIntegral V] {D : Set V} {x : Fin 6 → V.Fn}

lemma lifts_of_regular (reg : ∀ p : V, p ∉ D → ∀ i, x i ∈ V.fnLocal p) :
    ProjectiveLifts D x := by
  intro p hp
  have val (u : V.Fn) : u ∈ V.fnLocal p ∨ u⁻¹ ∈ V.fnLocal p :=
    ValuationRing.isInteger_or_isInteger (V.Os p) u
  obtain ⟨z,⟨Z,rfl⟩,nz,h,unit⟩ := normalize (V.fnLocal p) val x Finset.univ
  choose X hX using fun i => (show ∃ a, V.toFn p a = V.toFn p Z*x i from h i (Finset.mem_univ _))
  have mem : Z ∈ divisorialSub V Dᶜ p := by
    obtain ⟨s,hs,rfl⟩ := V.exists_regAt Z
    apply (mem_divisorialSub V Dᶜ hs).mpr
    filter_upwards [hs.eventually] with y hy hD
    have e : V.toFn p (s p) = V.toFn y (s y) := hs.toFn.trans hy.toFn.symm
    rw [e] at unit
    rcases unit with g|⟨i,g⟩
    · exact (show s y = 1 from V.toFn_injective y (g.trans (map_one _).symm)) ▸ isUnit_one
    obtain ⟨b,hb⟩ := reg y hD i
    exact IsUnit.of_mul_eq_one b (V.toFn_injective y (by rw [map_mul,hb,g,map_one]))
  refine ⟨⟨Z,mem⟩,X,nz,hX,?_⟩
  rcases unit with g|⟨i,g⟩
  · left
    change IsUnit Z
    rw [V.toFn_injective p (g.trans (map_one _).symm)]
    exact isUnit_one
  right
  refine ⟨i,?_⟩
  rw [V.toFn_injective p ((hX i).trans (g.trans (map_one _).symm))]
  exact isUnit_one

#print axioms lifts_of_regular
end
end Erdos887
end

/-! ## Generation.lean -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence
open scoped TensorProduct
namespace Erdos887
noncomputable section

lemma generated {k K : Type} [Field k] [Field K] [Algebra k K] (x : Fin 6 → K)
    (test : ∀ (A : Type) [CommRing A] (g h : K →+* A),
      g.comp (algebraMap k K) = h.comp (algebraMap k K) → (∀ i, g (x i) = h (x i)) → g = h) :
    IntermediateField.adjoin k (Set.range x) = ⊤ := by
  let L := IntermediateField.adjoin k (Set.range x)
  let g : K →+* K ⊗[L] K := algebraMap K _
  let h : K →+* K ⊗[L] K := (Algebra.TensorProduct.includeRight (R := L) (A := K) (B := K)).toRingHom
  have agree (a : K) (ha : a ∈ L) : g a = h a :=
    Algebra.TensorProduct.tmul_one_eq_one_tmul (R := L) (A := K) (B := K) ⟨a,ha⟩
  have eq := test _ g h (RingHom.ext fun a => agree _ (L.algebraMap_mem a))
    (fun i => agree _ (IntermediateField.subset_adjoin k _ ⟨i,rfl⟩))
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one L (one_ne_zero : (1 : K) ≠ 0)
  apply top_unique
  intro a _
  have E : a ⊗ₜ[L] (1 : K) = (1 : K) ⊗ₜ[L] a := DFunLike.congr_fun eq a
  have H := congrArg (TensorProduct.lid L K ∘ TensorProduct.map φ (LinearMap.id : K →ₗ[L] K)) E
  have M : (φ a : K) = a := by simpa [hφ,Algebra.smul_def] using H
  exact M ▸ (φ a).property

open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Erdos887Bridge

lemma generic_injective {V Y : Scheme} [AlgebraicGeometry.IsIntegral V]
    [AlgebraicGeometry.IsIntegral Y] {f : V ⟶ Y} (hf : Geometry.Birat f)
    {A : Type} [CommRing A] {g h : V.Fn →+* A}
    (eq : Sp.map g ≫ V.ptFn.hom ≫ f = Sp.map h ≫ V.ptFn.hom ≫ f) : g = h := by
  have := hf.isDominant
  have e : g.comp f.mapFn = h.comp f.mapFn := by
    apply Y.ptFn_map_injective
    apply Scheme.pt.ext
    rw [Scheme.pt.hom_map, Scheme.pt.hom_map, Sp.map_comp, Sp.map_comp,
      Category.assoc, Category.assoc, ← f.ptFn_comp]
    exact eq
  apply RingHom.ext
  intro v
  obtain ⟨w,rfl⟩ := hf.bijective_mapFn.surjective v
  exact DFunLike.congr_fun e w

variable (a : Fin 6 → ℚ)
abbrev F := pullback (model a) (spMap (algebraMap ℤ ℚ))
abbrev jF : F a ⟶ surface a := (genericFibre a).hom ≫ (surfaceChart a).hom ≫
  (boundaryOpen (boundary a) (boundary_closed a)).ι
abbrev firstF : F a ⟶ sp (Coordinates a) := pullback.fst _ _

def root (i : Fin 6) : Coordinates a := Ideal.Quotient.mk _ (MvPolynomial.X i)

lemma gen_on_chart {V Y : Scheme} [AlgebraicGeometry.IsIntegral V]
    [AlgebraicGeometry.IsIntegral Y] {f : V ⟶ Y} (hf : Geometry.Birat f)
    (i : Y ⟶ barSurface a) [Mono i] (q : (F a).pt V.Fn)
    (fac : q.hom ≫ jF a = V.ptFn.hom ≫ f ≫ i ≫ proj (projection a)) :
    letI := (f ≫ i ≫ geom (projection a)).spFn.toAlgebra
    IntermediateField.adjoin (AlgebraicClosure ℚ)
      (Set.range (fun l => ((firstF a).pt q).toRingHom (root a l))) = ⊤ := by
  let := (f ≫ i ≫ geom (projection a)).spFn.toAlgebra
  apply generated
  intro A _ g h hg hx
  have first : Sp.map g ≫ q.hom ≫ firstF a = Sp.map h ≫ q.hom ≫ firstF a := by
    let r := ((firstF a).pt q).toRingHom
    have e : g.comp r = h.comp r := by
      have u : (g.comp r).comp (Ideal.Quotient.mk (integralIdeal a)) =
          (h.comp r).comp (Ideal.Quotient.mk (integralIdeal a)) := by
        apply MvPolynomial.ringHom_ext
        · intro z; exact DFunLike.congr_fun (Subsingleton.elim
            (((g.comp r).comp (Ideal.Quotient.mk (integralIdeal a))).comp MvPolynomial.C)
            (((h.comp r).comp (Ideal.Quotient.mk (integralIdeal a))).comp MvPolynomial.C)) z
        exact hx
      exact RingHom.ext fun z => by
        obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
        exact DFunLike.congr_fun u p
    have fac' : Sp.map r = q.hom ≫ firstF a :=
      congrArg Scheme.pt.hom (Sp.pt_toRingHom ((firstF a).pt q))
    rw [← fac', ← Sp.map_comp, ← Sp.map_comp, e]
  have same : Sp.map g ≫ q.hom = Sp.map h ≫ q.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]; exact first
    exact unique_to_rat _ _
  apply generic_injective hf
  apply (cancel_mono i).mp
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [← fac, ← Category.assoc (Sp.map g) q.hom, ← Category.assoc (Sp.map h) q.hom, same]
  simp only [Category.assoc]
  have e := congrArg Sp.map hg
  rw [Sp.map_comp,Sp.map_comp] at e
  have w := (f ≫ i ≫ geom (projection a)).ptFn_comp_sp
  change Sp.map g ≫ Sp.map (f ≫ i ≫ geom (projection a)).spFn = Sp.map h ≫ Sp.map (f ≫ i ≫ geom (projection a)).spFn at e
  rw [← w] at e
  exact e

#print axioms gen_on_chart
end
end Erdos887
end

/-! ## Coordinates.lean -/
section
/-! The remaining geometric input, expressed in function-field coordinates. -/
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence
namespace Erdos887
noncomputable section

def CoordinateData {k : Type} [Field k] {V : Scheme} [AlgebraicGeometry.IsIntegral V]
    (π : V ⟶ Sp k) (D : Set V) (a : Fin 6 → k) : Prop :=
  ∃ (x : Fin 6 → V.Fn) (s u : V.Fn),
    (∀ i, x i ^ 2 = π.spFn (a i)^2 + 2*s*π.spFn (a i) + u) ∧
    s^2-u ≠ 0 ∧ (∀ p : V, p ∉ D → ∀ i, x i ∈ V.fnLocal p) ∧
    (letI := π.spFn.toAlgebra
     IntermediateField.adjoin k (Set.range x) = ⊤)

theorem forms_of_data {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {Y V : Scheme} [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral V]
    {g : Y ⟶ Sp k} [IsSeparated g] {B : Set Y} {f : V ⟶ Y}
    (hr : Resolves g B f) (hy : 0 < topologicalKrullDim Y) (a : Fin 6 → k)
    (ha : Function.Injective a) (data : CoordinateData (f ≫ g) (f ⁻¹' B) a) :
    Eff (canonical (f ≫ g)^2 * boundaryLine (f ⁻¹' B)) := by
  let π := f ≫ g
  let := π.spFn.toAlgebra
  have : CharZero V.Fn := charZero_of_injective_ringHom π.spFn.injective
  obtain ⟨x,s,u,eq,off,lifts,gen⟩ := data
  have charts := charts_of_lifts a ha x s u eq (lifts_of_regular lifts)
  have sp : SpansParameters π s u := spanParameters a x s u eq gen
  have := hr.snc.smooth
  obtain ⟨n,hn⟩ := constRdim (f ≫ g)
  have h : SmoothN (f ≫ g) n := ⟨hr.snc.smooth,hn⟩
  have hp := dim_positive hr hy h
  have hle := dim_bound h sp
  rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
  · exact allCurveForms ⟨hr.snc,h⟩ a ha x s u eq off (moving_curve h sp)
      (curve_constants h sp) (fun _ => charts)
  have na := moving_surface h sp
  exact surfaceForms ⟨hr.snc,h⟩ a ha x s u eq (roots_ne_zero h a x s u eq na) na charts

def ResolutionCoordinates (a : Fin 6 → ℚ) : Prop :=
  ∀ (Y : Scheme.{0}) (i : Y ⟶ barSurface a),
    IsPositiveDimensionalSubvariety i →
    ¬ Set.range i ⊆ barBoundary a ∪ barBad a →
    ∀ (V : Scheme.{0}) (f : V ⟶ Y)
      (hr : Resolves (i ≫ geom (projection a)) (i ⁻¹' barBoundary a) f),
      letI := hr.integral
      CoordinateData (f ≫ i ≫ geom (projection a)) (f ⁻¹' (i ⁻¹' barBoundary a))
        (algebraMap ℚ (AlgebraicClosure ℚ) ∘ a)

theorem forms_of_coordinates (a : Fin 6 → ℚ) (ha : Function.Injective a)
    (data : ResolutionCoordinates a) : QuadraticForms a := by
  intro Y i hi hm V f hr
  have := hr.integral
  let b := algebraMap ℚ (AlgebraicClosure ℚ) ∘ a
  have hb : Function.Injective b := (algebraMap ℚ (AlgebraicClosure ℚ)).injective.comp ha
  obtain ⟨hY,hcl,hd⟩ := hi
  have hπ := (Comparison.projective_iff _).mp (projection_projective a)
  have hg : IsProjective (geom (projection a)) := by unfold OAI.NumberTheory.Vojta.geom; infer_instance
  have := IsProjective.isProper (geom (projection a))
  exact forms_of_data hr hd b hb (data Y i ⟨hY,hcl,hd⟩ hm V f hr)

#print axioms forms_of_coordinates
end
end Erdos887
end

/-! ## GenericPoint.lean -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Erdos887Bridge OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence
namespace Erdos887
noncomputable section

variable (a : Fin 6 → ℚ) {V : Scheme} [AlgebraicGeometry.IsIntegral V]

lemma chart_range (y : surface a) (hy : y ∉ boundary a) : y ∈ Set.range (jF a) := by
  let U := boundaryOpen (boundary a) (boundary_closed a)
  let z : U.toScheme := ⟨y,hy⟩
  refine ⟨(genericFibre a).inv ((surfaceChart a).inv z),?_⟩
  unfold jF
  rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc, ← Scheme.Hom.comp_apply (surfaceChart a).inv, Iso.inv_hom_id_assoc]
  rfl

omit [AlgebraicGeometry.IsIntegral V] in
lemma chart_point (g : V ⟶ surface a) (p : V) (hp : g p ∉ boundary a) :
    ∃ q : (F a).pt (V.Os p), (jF a).pt q = g.pt (V.ptOs p) := by
  have hy : (g.pt (V.ptOs p)).support ∈ Set.range (jF a) := by
    rw [Scheme.pt.support_pt, Scheme.pt.support_ptOs]
    exact chart_range a _ hp
  exact ⟨_,Scheme.pt.pt_lift _ _ hy⟩

lemma generic_chart (g : V ⟶ surface a) (p : V) (hp : g p ∉ boundary a)
    (good : g p ∉ jF a '' (firstF a ⁻¹' bad a)) :
    ∃ q : (F a).pt V.Fn, q.hom ≫ jF a = V.ptFn.hom ≫ g ∧
      ((firstF a).pt q).toRingHom (delta a) ≠ 0 ∧
      ∀ w : V, g w ∉ boundary a → ∀ t : Coordinates a,
        ((firstF a).pt q).toRingHom t ∈ V.fnLocal w := by
  obtain ⟨b,hb⟩ := chart_point a g p hp
  let q := b.map (V.toFn p)
  have he : (jF a).pt q = g.pt V.ptFn := by
    rw [show q = b.map (V.toFn p) from rfl, Scheme.pt.pt_map, hb, ← Scheme.pt.pt_map, V.map_toFn]
  refine ⟨q,congrArg Scheme.pt.hom he,?_,?_⟩
  · have hn : ((firstF a).pt b).toRingHom (delta a) ≠ 0 := by
      intro h
      apply good
      refine ⟨b.support,?_,?_⟩
      · change firstF a b.support ∈ bad a
        rw [← Scheme.pt.support_pt, ← Sp.pt_toRingHom ((firstF a).pt b)]
        change ((firstF a).pt b).toRingHom (delta a) ∈ (IsLocalRing.closedPoint (V.Os p)).asIdeal
        rw [h]; exact Ideal.zero_mem _
      rw [← Scheme.pt.support_pt,hb,Scheme.pt.support_pt,Scheme.pt.support_ptOs]
    unfold q
    rw [Scheme.pt.pt_map, Sp.toRingHom_map, RingHom.comp_apply]
    exact (map_ne_zero_iff _ (V.toFn_injective p)).mpr hn
  intro w hw t
  obtain ⟨l,hl⟩ := chart_point a g w hw
  have same : q = l.map (V.toFn w) := by
    apply (jF a).pt_injective
    rw [he, Scheme.pt.pt_map, hl, ← Scheme.pt.pt_map, V.map_toFn]
  rw [same, Scheme.pt.pt_map, Sp.toRingHom_map, RingHom.comp_apply]
  exact V.toFn_mem _ _

#print axioms generic_chart
end
end Erdos887
end

/-! ## Parameters.lean -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Erdos887Bridge OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence MvPolynomial
namespace Erdos887
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable (a : Fin 6 → ℚ) {K : Type} [Field K]

lemma point_quadric (φ : Coordinates a →+* K) (b : ℚ →+* K) (i : Fin 6) :
    let x := fun l => φ (root a l)
    (b (a 5)-b (a 0))*(x i^2-x 0^2) =
      (b (a i)-b (a 0))*(x 5^2-x 0^2+(b (a 5)-b (a 0))*(b (a i)-b (a 5))) := by
  let x := fun l => φ (root a l)
  let e := eval₂Hom b x
  have he : e.comp (algebraMap (MvPolynomial (Fin 6) ℤ) (MvPolynomial (Fin 6) ℚ)) =
      φ.comp (Ideal.Quotient.mk (integralIdeal a)) := by
    change e.comp (MvPolynomial.map (algebraMap ℤ ℚ)) = _
    apply MvPolynomial.ringHom_ext
    · intro z; exact DFunLike.congr_fun (Subsingleton.elim
        ((e.comp (MvPolynomial.map (algebraMap ℤ ℚ))).comp C)
        ((φ.comp (Ideal.Quotient.mk (integralIdeal a))).comp C)) z
    intro l
    rw [RingHom.comp_apply, MvPolynomial.map_X, eval₂Hom_X']
    rfl
  have van : equations a ≤ RingHom.ker e := by
    rw [← rational_equations]
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    apply Ideal.mem_comap.mpr
    apply RingHom.mem_ker.mpr
    change (e.comp _) p = 0
    rw [he,RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero]
  have h := RingHom.mem_ker.mp (van (Ideal.subset_span (Set.mem_range_self i)))
  simp only [e,quadric,map_sub,map_mul,map_add,map_pow,eval₂Hom_X',eval₂Hom_C] at h
  exact sub_eq_zero.mp h

set_option maxHeartbeats 600000 in
lemma parameters [CharZero K] (ha : Function.Injective a) (φ : Coordinates a →+* K)
    (b : ℚ →+* K) (good : φ (delta a) ≠ 0) :
    ∃ s u : K, (∀ i, φ (root a i)^2 = b (a i)^2 + 2*s*b (a i) + u) ∧ s^2-u ≠ 0 := by
  let x := fun l => φ (root a l)
  let q := a 5 - a 0
  let d := b (a 5)-b (a 0)
  have dn : d ≠ 0 := sub_ne_zero.mpr (b.injective.ne (ha.ne (by decide)))
  let s := (x 5^2-x 0^2-d*(b (a 5)+b (a 0)))/(2*d)
  let u := x 0^2 - b (a 0)^2 - 2*s*b (a 0)
  have se : 2*s*d = x 5^2-x 0^2-d*(b (a 5)+b (a 0)) := by
    unfold s; field_simp
  have eq (i : Fin 6) : x i^2 = b (a i)^2+2*s*b (a i)+u := by
    apply mul_left_cancel₀ dn
    unfold u d
    unfold d at se
    have H := point_quadric a φ b i
    change (b (a 5)-b (a 0))*(x i^2-x 0^2) =
      (b (a i)-b (a 0))*(x 5^2-x 0^2+(b (a 5)-b (a 0))*(b (a i)-b (a 5))) at H
    linear_combination H - (b (a i)-b (a 0))*se
  refine ⟨s,u,eq,?_⟩
  have num : (q.num : K) = (q.den : K)*d := by
    have H := congrArg b (Rat.den_mul_eq_num q)
    rw [map_mul,map_natCast,map_intCast] at H
    rw [← H,show b q = d from map_sub b _ _]
  have E : φ (delta a) = 4*(q.den : K)^4*d^2*(s^2-u) := by
    simp only [delta,map_sub,map_mul,map_pow,map_intCast,map_natCast,map_ofNat]
    change ((q.den : K)^2*(x 5^2-x 0^2)-(q.num : K)^2)^2-
      4*(q.num : K)^2*(q.den : K)^2*x 0^2 = _
    rw [num,eq,eq]
    unfold d
    ring
  exact right_ne_zero_of_mul (E ▸ good)

#print axioms parameters
end
end Erdos887
end

/-! ## Resolution.lean -/
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Erdos887Bridge OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence
namespace Erdos887
noncomputable section

theorem resolutionCoordinates (a : Fin 6 → ℚ) (ha : Function.Injective a) :
    ResolutionCoordinates a := by
  intro Y i hi hm V f hr
  have := hr.integral
  obtain ⟨hY,hcl,_⟩ := hi
  have hπ := (Comparison.projective_iff _).mp (projection_projective a)
  have hg : IsProjective (geom (projection a)) := by unfold OAI.NumberTheory.Vojta.geom; infer_instance
  have := IsProjective.isProper (geom (projection a))
  have := hr.projective
  have := IsProjective.of_comp f (i ≫ geom (projection a))
  have := IsProjective.isProper f
  have := hr.birat.surjective
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Set.not_subset.mp hm
  obtain ⟨p,rfl⟩ := f.surjective y
  let g := f ≫ i ≫ proj (projection a)
  obtain ⟨q,fac,good,reg⟩ := generic_chart a g p
    (fun h => hy (.inl h)) (fun h => hy (.inr h))
  let π := f ≫ i ≫ geom (projection a)
  have : CharZero V.Fn := charZero_of_injective_ringHom π.spFn.injective
  let φ := ((firstF a).pt q).toRingHom
  obtain ⟨s,u,eq,off⟩ := parameters a ha φ
    (π.spFn.comp (algebraMap ℚ (AlgebraicClosure ℚ))) good
  exact ⟨fun l => φ (root a l),s,u,eq,off,fun w hw l => reg w hw (root a l),
    gen_on_chart a hr.birat i q fac⟩

theorem quadraticForms (a : Fin 6 → ℚ) (ha : Function.Injective a) : QuadraticForms a :=
  forms_of_coordinates a ha (resolutionCoordinates a ha)

#print axioms resolutionCoordinates
#print axioms quadraticForms
end
end Erdos887
end

/-! ## StrongBLBridge.lean -/
section
/-! Full integration with the upstream strong Bombieri–Lang proof. -/
open OAI.NumberTheory.Vojta

namespace Erdos887

theorem upstreamStrongBL : StrongBombieriLang := strong_bombieri_lang

theorem sixSquare_of_forms
    (forms : ∀ a : Fin 6 → ℚ, Function.Injective a → QuadraticForms a) :
    SixSquareTheorem :=
  fun a ha => finite_of_log a upstreamStrongBL ha (log_of_forms a (forms a ha))

theorem upper_of_forms
    (forms : ∀ a : Fin 6 → ℚ, Function.Injective a → QuadraticForms a)
    (C : ℝ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (window C n).card ≤ 5 :=
  eventual_five (sixSquare_of_forms forms) C hc

theorem upper_of_coordinates
    (data : ∀ a : Fin 6 → ℚ, Function.Injective a → ResolutionCoordinates a)
    (C : ℝ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (window C n).card ≤ 5 :=
  upper_of_forms (fun a ha => forms_of_coordinates a ha (data a ha)) C hc

theorem sixSquare : SixSquareTheorem := sixSquare_of_forms quadraticForms

theorem upper (C : ℝ) (hc : 0 < C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (window C n).card ≤ 5 :=
  eventual_five sixSquare C hc

theorem exact_five (C : ℝ) (hc : 2 * Real.sqrt 3 < C) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ¬ IsSquare n ∧ (window C n).card = 5 := by
  obtain ⟨M,hm⟩ := upper C (lt_of_le_of_lt (by positivity) hc)
  obtain ⟨n,hn,ns,lo⟩ := sharpness C hc (max M N)
  exact ⟨n,by omega,ns,le_antisymm (hm n (by omega)) lo⟩

/-- The strict divisor window, with the optimal universal eventual bound. -/
theorem erdos887 :
    IsLeast {K : ℕ | ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (window C n).card ≤ K} 5 := by
  refine ⟨upper, ?_⟩
  intro K hK
  let C := 2 * Real.sqrt 3 + 1
  obtain ⟨N,hN⟩ := hK C (by unfold C; positivity)
  obtain ⟨n,hn,_,eq⟩ := exact_five C (by unfold C; linarith) N
  exact eq ▸ hN n hn.le

#print axioms upstreamStrongBL
#print axioms sixSquare
#print axioms upper
#print axioms exact_five
#print axioms erdos887

end Erdos887
end

/-! ## Verify.lean -/
section
/-! Restate the result using only Mathlib in the statement. -/
namespace Erdos887Verification
open scoped Classical

theorem optimal :
    IsLeast {K : ℕ | ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n.divisors.filter fun (d : ℕ) => Real.sqrt n < (d : ℝ) ∧
        (d : ℝ) < Real.sqrt n + C * Real.sqrt (Real.sqrt n)).card ≤ K} 5 :=
  Erdos887.erdos887

theorem attained (C : ℝ) (hc : 2 * Real.sqrt 3 < C) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ¬ IsSquare n ∧
      (n.divisors.filter fun (d : ℕ) => Real.sqrt n < (d : ℝ) ∧
        (d : ℝ) < Real.sqrt n + C * Real.sqrt (Real.sqrt n)).card = 5 :=
  Erdos887.exact_five C hc N

open Polynomial in
theorem six_polynomials (a : Fin 6 → ℚ) (ha : Function.Injective a) :
    {p : ℚ[X] | p.Monic ∧ p.natDegree = 2 ∧ p.coeff 1 ^ 2 - 4 * p.coeff 0 ≠ 0 ∧
      ∀ i, ∃ m : ℤ, (m : ℚ)^2 = p.eval (a i)}.Finite := by
  let pair := fun p : ℚ[X] => (p.coeff 1 / 2,p.coeff 0)
  have val (p : ℚ[X]) (hm : p.Monic) (hd : p.natDegree = 2) (z : ℚ) :
      p.eval z = Erdos887.evalQuadratic (pair p) z := by
    have hc := hm.coeff_natDegree
    rw [hd] at hc
    rw [Polynomial.eval_eq_sum_range,hd]
    simp [Finset.sum_range_succ,hc,Erdos887.evalQuadratic,pair]
    ring
  refine Set.Finite.of_injOn (f := pair) ?_ ?_ (Erdos887.sixSquare a ha)
  · rintro p ⟨hm,hd,hn,h⟩
    refine ⟨?_,fun i => ?_⟩
    · intro he
      apply hn
      dsimp [pair] at he
      linear_combination 4*he
    rw [← val p hm hd]
    exact h i
  · rintro p ⟨hp,dp,_⟩ q ⟨hq,dq,_⟩ eq
    exact Polynomial.funext fun z => by rw [val p hp dp, val q hq dq, eq]

#print axioms six_polynomials
#print axioms optimal
#print axioms attained

open Lean in
run_cmd do
  for decl in [``optimal, ``attained, ``six_polynomials, ``Erdos887.sixSquare] do
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

end Erdos887Verification
end
