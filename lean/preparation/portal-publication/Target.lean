import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

open scoped BigOperators Polynomial

universe u

/-- Zero and the last positive exponent are separate labels for evaluation at zero. -/
def wanReduceLabel (last n : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) % last + 1

abbrev wanLast (F : Type u) [Fintype F] : ℕ := Fintype.card F - 1

noncomputable def wanOrbitLabels (K F : Type*) [Field K] [Fintype K]
    [Field F] [Fintype F] [Algebra K F] (r : ℕ) : Finset ℕ :=
  ((Finset.range (r + 1)) ×ˢ (Finset.range (Module.finrank K F))).image
    fun ei => wanReduceLabel (wanLast F) (ei.1 * Fintype.card K ^ ei.2)

noncomputable def wanDualOrbitLabels (K F : Type*) [Field K] [Fintype K]
    [Field F] [Fintype F] [Algebra K F] (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (wanLast F)).filter fun j =>
    j = 0 ∨ wanLast F - j ∉ wanOrbitLabels K F r

noncomputable def wanInterpolate {F : Type u} [Field F] [Fintype F] (w : F → F) : F[X] := by
  classical
  exact Lagrange.interpolate Finset.univ id w

/-- Interpolation support for the reflected dual below the final cutoff. -/
def wanReflectedWord (p : ℕ) (F : Type u) [Fact p.Prime] [Field F] [Fintype F]
    [Algebra (ZMod p) F] (r : ℕ) (w : F → ZMod p) : Prop :=
  if r < wanLast F then
    ∀ j ∉ wanDualOrbitLabels (ZMod p) F r,
      (wanInterpolate (algebraMap (ZMod p) F ∘ w)).coeff j = 0
  else w = 0

noncomputable def wanBalancedComposition (p q : ℕ) [NeZero p] : ZMod p →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => q / p)

/-- The balanced Fourier coefficient, normalized by the dual size and the number of lifts. -/
noncomputable def wanCumulativeFormula (p : ℕ) (F : Type u) [Fact p.Prime] [Field F]
    [Fintype F] [Algebra (ZMod p) F] (ζ : ℂ) (r : ℕ) : ℂ := by
  classical
  let q := Fintype.card F
  let m := Module.finrank (ZMod p) F
  let d := (wanOrbitLabels (ZMod p) F r).card
  exact (p ^ (m * (r + 1) - d) : ℕ) *
    ((∑ w : {w : F → ZMod p // wanReflectedWord p F r w},
        ∏ x : F, ∑ a : ZMod p,
          MvPolynomial.C (ζ ^ (w.val x * a).val) * MvPolynomial.X a).coeff
        (wanBalancedComposition p q) /
      (p ^ (q - d) : ℕ))

/-- Wan, Problem 5.2, with the degree cutoffs in the published range. -/
def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) (F : Type u) [Fact p.Prime] [Field F] [Fintype F] [CharP F p]
    (ψ : AddChar (ZMod p) ℂ), ψ ≠ 1 →
    letI : Algebra (ZMod p) F := ZMod.algebra F p
    let q := Fintype.card F
    let S (f : F[X]) := ∑ x : F, ψ (Algebra.trace (ZMod p) F (f.eval x))
    let U := wanCumulativeFormula p F (ψ 1)
    (∀ r : ℕ, r ≤ q - 1 →
      (Nat.card {f : F[X] // f.degree ≤ (r : WithBot ℕ) ∧ S f = 0} : ℂ) = U r) ∧
    (Nat.card {f : F[X] // f.degree = 0 ∧ S f = 0} = 0 ∧ U 0 = 0) ∧
    (∀ r : ℕ, r + 1 ≤ q - 1 →
      (Nat.card {f : F[X] // f.degree = ((r + 1 : ℕ) : WithBot ℕ) ∧ S f = 0} : ℂ) =
        U (r + 1) - U r) ∧
    U (q - 1) = ((q / p) ^ q * Nat.multinomial Finset.univ (fun _ : ZMod p => q / p) : ℕ)
