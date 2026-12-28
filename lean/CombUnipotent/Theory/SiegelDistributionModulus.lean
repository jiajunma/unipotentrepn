import CombUnipotent.Theory.SiegelDistributionDet

/-! # Vacuum-preserving source actions and the half power of the Levi determinant -/

noncomputable section

namespace BMSZ.Theory.SiegelDistribution
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open ClassicalSpace SiegelSeed
open Real (exp)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
  (P : SiegelSeed.Frame C) (h : C.IsHoweDual D) {n : ℕ}
  (F : Adapted (C.howeSpace D h) n)
open CompactFrame
variable {P h F} {k : K n} (a : Aligned P h F k)

variable [FiniteDimensional ℂ W] {g : C.realGroup} (hg : Keeps P.X g) (u : D.realGroup)

theorem full_norm : ‖LinearMap.det u.val.symm.toLinearMap‖ = 1 := by
  have h := congrArg norm (Fock.full_square u⁻¹)
  rw [norm_mul,norm_one] at h
  change ‖Fock.full u⁻¹‖ = 1
  nlinarith [norm_nonneg (Fock.full u⁻¹)]

theorem modulus :
    |HalfDensity.jac (position _ (vertical a hg u))| =
      ‖LinearMap.det (P.block hg)‖ ^ finrank ℂ W := by
  have h := congrArg norm (jacobian a hg u)
  rwa [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_pow,full_norm,one_pow,one_mul,
    norm_pow] at h

theorem density :
    HalfDensity.scalar (position _ (vertical a hg u)) =
      (Real.sqrt (‖LinearMap.det (P.block hg)‖ ^ finrank ℂ W) : ℂ) := by
  rw [HalfDensity.scalar,modulus a hg u]

theorem density_one (h₁ : Keeps P.X (1 : C.realGroup)) :
    HalfDensity.scalar (position _ (vertical a h₁ u)) = 1 := by
  rw [density a h₁ u,show P.block h₁ = LinearMap.id from rfl,LinearMap.det_id,
    norm_one,one_pow,Real.sqrt_one,Complex.ofReal_one]

theorem density_identity (h₁ : g = 1) :
    HalfDensity.scalar (position _ (vertical a hg u)) = 1 := by
  subst g
  exact density_one a u hg

end BMSZ.Theory.SiegelDistribution
