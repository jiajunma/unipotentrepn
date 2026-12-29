import CombUnipotent.Howe.HistoryArrow
import CombUnipotent.Howe.SmoothZero

/-! # The polynomial quotient when the target space is zero -/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open ClassicalGroup BMSZ.Howe.SmoothTower

variable {S A : ClassicalGroup} {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
  {X : Type} [AddCommGroup X] [Module ℂ X]

include Z in
theorem zero_variables (hz : S.sig.dim = 0) : IsEmpty ι := by
  have : Subsingleton S.V := finrank_zero_iff.mp ((defining_dim S).trans hz)
  refine ⟨fun i ↦ ?_⟩
  have he : β (fun _ ↦ 0) = β (fun _ ↦ 1) := by
    ext x
    rw [Subsingleton.elim x 0,map_zero,map_zero]
  exact zero_ne_one (congrFun (Z.chart.injective he) i)

theorem zero_quotient (M : HC (ClassicalLift.source S A) X)
    (hz : S.sig.dim = 0) (hx : FiniteDimensional ℂ X ∧ finrank ℂ X ≤ 1) :
    FiniteDimensional ℂ (Z.Full M) ∧ finrank ℂ (Z.Full M) ≤ 1 := by
  have := hx.1
  have := Z.zero_variables hz
  let e := (MvPolynomial.isEmptyAlgEquiv ℂ ι).toLinearEquiv
  have : FiniteDimensional ℂ (Pol ι) := FiniteDimensional.of_injective e.toLinearMap e.injective
  refine ⟨inferInstance,(Z.relations M).finrank_quotient_le.trans ?_⟩
  rw [finrank_tensorProduct,show finrank ℂ (Pol ι) = 1 from e.finrank_eq.trans (finrank_self ℂ),
    one_mul]
  exact hx.2

end BMSZ.AC.Model
