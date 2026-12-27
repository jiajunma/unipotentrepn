import CombUnipotent.Analysis.IntegralFockCover
import CombUnipotent.Analysis.IntegralFockFrame
import CombUnipotent.Analysis.PositiveOscillatorCharts

/-! # The finite-cover real axes for the defining classical group -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Polar.Lie RootDensity SectionTen.Moment SectionTen.Moment.Fock
  SectionTen.Moment.Fock.Schrodinger NormedSpace
open scoped Matrix.Norms.Operator

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel H} {a : Signature}
  (D : Extension G M a) [IsTopologicalGroup G] [T2Space G]
  (hf : (D.cover.proj.ker : Set G).Finite)

private def baseLine (M : C.MatrixModel H) (i : Schrodinger.Index C) (t : ℝ) : H :=
  M.rep.symm ⟨exEquiv (matrices C) (t • (vectors C i).val),
    ex_real (matrices C) ((real C).smul_mem t (noncompactVector i).prop.1)⟩

def directions (i : Schrodinger.Index C) := matrices C (vectors C i).val

private theorem base_matrix (M : C.MatrixModel H) (i : Schrodinger.Index C) (t : ℝ) :
    mat M (baseLine M i t) = exp (t • directions i) := by
  change matrices C ((M.rep (baseLine M i t)).val.toLinearMap) = _
  rw [baseLine,M.rep.apply_symm_apply]
  exact (ex_map (matrices C) _).trans (congrArg exp (map_smul (matrices C) _ _))

include hf in
private theorem exists_line (i : Schrodinger.Index C) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ (∀ s t, γ (s+t) = γ s * γ t) ∧ Continuous γ ∧
      ∀ t, D.cover.proj (γ t) = baseLine M i t := by
  refine D.cover.lift_line hf _ ?_ ?_ ?_
  · apply D.native.continuous_iff.mpr
    change Continuous (fun t ↦ mat M (baseLine M i t))
    simp only [base_matrix]
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  · apply mat_injective M
    rw [base_matrix,map_one,zero_smul,NormedSpace.exp_zero]
  · intro s t
    apply mat_injective M
    rw [map_mul,base_matrix,base_matrix,base_matrix,add_smul]
    exact exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

def paths : Paths V G (Schrodinger.Index C) where
  line i := (D.exists_line hf i).choose
  coeff := coefficients C

theorem paths_linear : ∃ b : Coordinate V →ₗ[ℂ] Schrodinger.Index C → ℂ, ∀ z, b z = (D.paths hf).coeff z :=
  ⟨coefficients C,fun _ ↦ rfl⟩

def represent : G →* Mat V := (mat M).comp D.cover.proj

theorem paths_matrix (i : Schrodinger.Index C) (t : ℝ) :
    D.represent ((D.paths hf).line i t) = exp (t • directions i) := by
  rw [represent,MonoidHom.comp_apply,paths,(D.exists_line hf i).choose_spec.2.2.2,base_matrix]

theorem paths_strict (i : Schrodinger.Index C) :
    HasStrictDerivAt (fun t ↦ D.represent ((D.paths hf).line i t)) (directions i) 0 := by
  simp only [paths_matrix]
  simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using! hasStrictDerivAt_exp_smul_const (directions i) (0:ℝ)

def axes : Axes D.defining.data.rep (D.paths hf) where
  axis i := {
    zero := (D.exists_line hf i).choose_spec.1
    add := (D.exists_line hf i).choose_spec.2.1
    cont := (D.exists_line hf i).choose_spec.2.2.1
    Z := vectors C i
    tangent := by
      intro L
      let B := ((L.restrictScalars ℝ).comp (matrices C).symm.toLinearMap).toContinuousLinearMap
      have hv := B.hasFDerivAt.comp_hasDerivAt (0:ℝ) (D.paths_strict hf i).hasDerivAt
      have h (X) : B (matrices C X) = L X := by
        change L ((matrices C).symm (matrices C X)) = _
        rw [AlgEquiv.symm_apply_apply]
      change HasDerivAt (fun t ↦ B (matrices C
        (D.defining.data.rep ((D.paths hf).line i t)).val.toLinearMap))
        (B (matrices C (vectors C i).val)) 0 at hv
      rw [show (fun t ↦ B (matrices C
        (D.defining.data.rep ((D.paths hf).line i t)).val.toLinearMap)) =
        (fun t ↦ L (D.defining.data.rep ((D.paths hf).line i t)).val.toLinearMap) from
          funext fun _ ↦ h _,h] at hv
      exact hv }
  spans := coefficients_sum
  flip := by
    obtain ⟨k,hk⟩ := D.cover.onto M.L
    refine ⟨k,?_⟩
    change (M.rep (D.cover.proj k)).val.toLinearMap = _
    rw [hk,M.rep_L]; rfl

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
