import CombUnipotent.Analysis.SymplecticVacuum
import CombUnipotent.Analysis.StarExactIrreducible

/-! # Nonvanishing and the first quotient of the reverse integral -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

open Heisenberg.TensorIdentification StarExact
variable {l m n : ℕ} {H G L : Type*} [Group G] [Group H] [Group L]
  [TopologicalSpace H] [TopologicalSpace L]
  (O : Oscillator (L × H) n)
  {X : Product l m ≃L[ℂ] Model n} {j : G →* L}

def trivialFull :=
  residual (source O) (target O).act (commutes O)

variable [MeasurableSpace H] {dh : Measure H}
  {P : Pairing (Product l m) (Product l m)}
  (A : Ambient (move X O j) P dh)

namespace Rallis

def projection (P : Pairing (Product l m) (Product l m)) (X : Product l m ≃L[ℂ] Model n) :=
  P.ker.mkQL.comp X.symm.toContinuousLinearMap

include A
theorem formula (z : Model n) (y : Product l m) :
    P (X.symm z) y = ∫ h, O.coeff (1,h) z (dual X y) ∂dh := by
  rw [A.formula]
  simp only [map_one,coeff_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem nonzero (hμ : dh ≠ 0)
    (ha : Integrable (fun h ↦ O.vacuum (1,h)) dh)
    (hp : ∀ h, ∃ t : ℝ, 0 < t ∧ O.vacuum (1,h) = t) :
    projection P X (Vacuum.vector n) ≠ 0 := by
  choose f hf he using hp
  have hz : Integrable f dh := by
    simp_rw [he] at ha
    simpa using ha.re
  intro h
  have hh : X.symm (Vacuum.vector n) ∈ P.ker := (Submodule.Quotient.mk_eq_zero _).mp h
  have h0 : P (X.symm (Vacuum.vector n)) ((dual X).symm (Vacuum.vector n)) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hh) _
  rw [formula O A,ContinuousLinearEquiv.apply_symm_apply] at h0
  change ∫ h, O.vacuum (1,h) ∂dh = 0 at h0
  simp_rw [he,integral_complex_ofReal] at h0
  exact Complex.ofReal_ne_zero.mpr (Positive.integral_positive hμ hz hf).ne' h0

theorem translated [MeasurableMul H] [dh.IsMulRightInvariant] (h : H) (z : Model n) :
    projection P X (source O h z) = projection P X z := by
  unfold projection
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro y
  rw [map_sub,LinearMap.sub_apply,formula O A,formula O A,LinearMap.zero_apply,sub_eq_zero]
  have he (g) : O.coeff (1,g) (source O h z) (dual X y) = O.coeff (1,g*h) z (dual X y) := by
    simp only [Oscillator.coeff,Implementer.coeff_apply,source,ContinuousLinearEquiv.coe_coe,← O.mul]
    simp
  simp_rw [he]
  exact integral_mul_right_eq_self (μ := dh) (fun g ↦ O.coeff (1,g) z (dual X y)) h

theorem stage [MeasurableMul H] [dh.IsMulRightInvariant]
    (hμ : dh ≠ 0) (ha : Integrable (fun h ↦ O.vacuum (1,h)) dh)
    (hp : ∀ h, ∃ t : ℝ, 0 < t ∧ O.vacuum (1,h) = t)
    (hi : Positive.Irreducible (trivialFull O)) :
    Stage (source O) (target O).act (projection P X) A.left := by
  have hs : Function.Surjective (projection P X) := P.ker.mkQ_surjective.comp X.symm.surjective
  have ho : IsOpenMap (projection P X) := P.ker.isOpenMap_mkQ.comp X.symm.isOpenMap
  have hk : IsClosed ((projection P X).ker : Set (Model n)) := by
    have he : ((projection P X).ker : Set (Model n)) = X.symm ⁻¹' (P.ker : Set (Product l m)) :=
      Set.ext fun _ ↦ Submodule.Quotient.mk_eq_zero _
    rw [he]
    exact (Pairing.closed_kernel A.cont).preimage X.symm.continuous
  refine stage_of_irreducible (commutes O) hi hs ho hk (translated O A) ?_
    (nonzero O A hμ ha hp)
  intro g z
  change P.ker.mkQ (X.symm (O.move.left g z)) =
    A.left g (P.ker.mkQ (X.symm z))
  rw [Ambient.left_mk]
  simp only [move,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

end Rallis

end BMSZ.Analysis.Symplectic
