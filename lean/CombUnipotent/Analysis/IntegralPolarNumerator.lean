import CombUnipotent.Analysis.IntegralPolarPolynomial
import CombUnipotent.Analysis.IntegralPolarIsometry

/-! # Polynomial numerators for the local isometries -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
open Module MvPolynomial
open scoped Classical TensorProduct

variable {ι M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit.Reflect

variable [FiniteDimensional ℂ M] {F : (ι → ℂ) → Module.End ℂ M}

namespace Expression

omit [FiniteDimensional ℂ M] in
theorem matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Basis κ ℂ M) (hf : Expression F) (i j : κ) :
    Scalar (fun z ↦ LinearMap.toMatrixAlgEquiv b (F z) i j) := by
  simp only [LinearMap.toMatrixAlgEquiv_apply]
  exact hf.profile ((b.coord i).comp (LinearMap.applyₗ (b j)))

theorem det (hf : Expression F) : Scalar (fun z ↦ LinearMap.det (F z)) := by
  let b := Module.finBasis ℂ M
  have he (A : Module.End ℂ M) :
      LinearMap.det A = (LinearMap.toMatrixAlgEquiv b A).det :=
    (LinearMap.det_toMatrix b A).symm
  simp only [he]
  exact Scalar.det (hf.matrix b)

theorem adjugate (hf : Expression F) : Expression (fun z ↦ adj (F z)) := by
  let b := Module.finBasis ℂ M
  let e := LinearMap.toMatrixAlgEquiv b
  let A := fun z ↦ (e (F z)).adjugate
  have hh (i j) : Scalar (fun z ↦ A z i j) := by
    simp only [A,Matrix.adjugate_apply]
    apply Scalar.det
    intro k l
    by_cases he : k = j
    · simp only [he,Matrix.updateRow_self]; exact Scalar.const _
    simp only [Matrix.updateRow_ne he]
    exact hf.matrix _ _ _
  have hx : Expression A := by
    have h (z) : A z = ∑ i, ∑ j, A z i j • Matrix.single i j (1:ℂ) := by
      ext i j
      simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
    conv => arg 1; rw [funext h]
    apply sum
    intro i
    apply sum
    intro j
    exact smul (hh i j) (constant _)
  exact hx.post e.symm.toLinearMap

end Expression

variable {Q : ClassicalSpace M} {P : ClassicalSpace N}
  {u : Module.End ℂ M} {f : M →ₗ[ℂ] N}
  {g : (ι → ℂ) → (M →ₗ[ℂ] N)}

theorem pivot_regular (hg : Expression g) :
    Expression (fun z ↦ pivot Q P u f (g z)) :=
  (Expression.constant 1).add ((Expression.constant u).comp
    ((hg.post (Q.bilAdjoint P)).comp (Expression.constant f)))

theorem numerator_regular (hg : Expression g) :
    Expression (fun z ↦ numerator Q P u f (g z)) := by
  have hr := (Expression.constant f).add hg
  have hp := pivot_regular (Q := Q) (P := P) (u := u) (f := f) hg
  exact (hr.comp (hp.adjugate.comp ((Expression.constant u).comp
    (hr.post (Q.bilAdjoint P))))).sub (Expression.smul hp.det (Expression.constant 1))

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
