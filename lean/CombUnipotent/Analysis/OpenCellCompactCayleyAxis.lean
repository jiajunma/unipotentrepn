import CombUnipotent.Analysis.OpenCellCompactCayleyDifferentiable

/-! # Restriction of a matrix character to positive scalars -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  (ψ : P →* ℂ) (hk : ∀ g, S.T g = 1 → ψ g = 1)

def scalarLine (D : Datum I U) (t : ℝ) : D.levi × D.rad := (Real.exp t • D.eye,0)

theorem scalar_mem (t : ℝ) : scalarLine D t ∈ Set.range S.coord := by
  rw [S.range_coord]
  have he := (isUnit_iff_ne_zero.mpr (Real.exp_pos t).ne').map
    (algebraMap ℝ (U →L[ℝ] U))
  rw [Algebra.algebraMap_eq_smul_one] at he
  exact he

def axis (t : ℝ) : P := (S.scalar_mem t).choose

theorem axis_spec (t : ℝ) : S.A (S.axis t) = Real.exp t • D.eye :=
  congrArg Prod.fst (S.scalar_mem t).choose_spec

include hk in
theorem value_eq {p q : P} (he : S.A p = S.A q) : ψ p = ψ q := by
  have hv := S.shear_trivial ψ hk _ (S.A_same he.symm)
  calc
    ψ p = ψ (p*q⁻¹*q) := by rw [inv_mul_cancel_right]
    _ = ψ q := by rw [map_mul,hv,one_mul]

include hk in
theorem axis_mul (s t : ℝ) : ψ (S.axis (s+t)) = ψ (S.axis s) * ψ (S.axis t) := by
  rw [← map_mul]
  apply S.value_eq ψ hk
  rw [S.A_mul,S.axis_spec,S.axis_spec,S.axis_spec,Real.exp_add]
  apply Subtype.ext
  change (Real.exp s*Real.exp t) • (1:(U →L[ℝ] U)) =
    (Real.exp s • (1:(U →L[ℝ] U)))*(Real.exp t • (1:(U →L[ℝ] U)))
  rw [smul_mul_assoc,one_mul,smul_smul]

include hk in
theorem axis_one : ψ (S.axis 0) = 1 := by
  rw [← map_one ψ]
  exact S.value_eq ψ hk (by rw [S.axis_spec,S.A_one,Real.exp_zero,one_smul])

include hk in
theorem axis_cont (hc : Continuous ψ) : Continuous (ψ ∘ S.axis) := by
  have hline : Continuous (scalarLine D) := by unfold scalarLine; fun_prop
  have hm : Continuous (S.T ∘ S.axis) := by
    have hh : S.T ∘ S.axis = decode ∘ scalarLine D := by
      funext t
      exact (S.decode_coord (S.axis t)).symm.trans (congrArg decode (S.scalar_mem t).choose_spec)
    rw [hh]
    exact S.decode_cont.comp_continuous hline (S.scalar_mem ·)
  rw [continuous_iff_isClosed]
  intro F hF
  have he : (ψ ∘ S.axis) ⁻¹' F = (S.T ∘ S.axis) ⁻¹' (S.T '' (ψ ⁻¹' F)) := by
    ext t
    constructor
    · intro ht
      exact ⟨S.axis t,ht,rfl⟩
    · rintro ⟨p,hp,he⟩
      have ha : S.A p = S.A (S.axis t) :=
        Subtype.ext (show S.top p = S.top (S.axis t) by
          rw [top,top,show S.T p = S.T (S.axis t) from he])
      exact (show ψ (S.axis t) ∈ F by rw [← S.value_eq ψ hk ha]; exact hp)
  rw [he]
  exact (S.proper.isClosedMap _ (hF.preimage hc)).preimage hm
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
