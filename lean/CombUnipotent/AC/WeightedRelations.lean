import CombUnipotent.AC.WeightedProjection
import CombUnipotent.AC.WeightedCompact

/-! # Identifying the raw compact and trace span with the full kernel -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open MvPolynomial BMSZ.AC.Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

open Filtered Filtered.Natural
variable {M : HC s X} (F : HC.Filtration M)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (hs : ClassicalCover s)

namespace Model

theorem axes_span (B : Q.p) (z : Pol ι ⊗[ℂ] X) :
    (Z.relative M hv hs).act B z ∈ Relative.underlying
      (Z.weightedCompact F hv hs) (Z.weightedTrace d F) := by
  let T := Z.relative M hv hs
  have h := congrArg (fun A ↦ T.act A z) (d.axes.sum_repr B)
  rw [map_sum,LinearMap.sum_apply] at h
  rw [← h]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul,LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  change (Z.relative M hv hs).act (d.axes i) z ∈ _
  rw [← Z.weighted_axis d F hv hs]
  exact Relative.operator_mem _ i z

theorem weighted_kernel :
    (Z.weightedProjection F).base.ker = Relative.underlying
      (Z.weightedCompact F hv hs) (Z.weightedTrace d F) := by
  apply le_antisymm
  · change (Z.relations M).mkQ.ker ≤ _
    rw [Submodule.ker_mkQ,Z.trace_relations M hv hs]
    apply Submodule.span_le.mpr
    rintro _ (⟨u,p,x,rfl⟩|⟨g,p,x,rfl⟩)
    · have h := Z.axes_span d F hv hs (traceDirection Q u) (p ⊗ₜ[ℂ] x)
      rw [Z.relative_lie] at h
      exact h
    exact Relative.compact_mem _ g (p ⊗ₜ[ℂ] x)
  refine Relative.relations_le (fun g z ↦ ?_) (fun i z ↦ ?_)
  · rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    change (Z.weightedProjection F).base ((Z.relative M hv hs).coeff g z) = _
    induction z using TensorProduct.inductionOn with
    | tmul p x =>
      rw [Z.relative_compact,Z.weightedProjection_tmul,Z.weightedProjection_tmul]
      exact Z.compact_relation M g p x
    | add _ _ h k => rw [map_add,map_add,h,k,map_add]
  rw [LinearMap.mem_ker,Z.weighted_axis d F hv hs]
  induction z using TensorProduct.inductionOn with
  | tmul p x =>
    rw [Z.relative_lie,map_add,Z.weightedProjection_tmul,Z.weightedProjection_tmul]
    exact Z.lie_relation M _ p x
  | add _ _ h k => rw [map_add,map_add,h,k,zero_add]

theorem weighted_saturation :
    (Z.weightedProjection F).lift.ker = Rees.saturation (M := ↥(Z.weighted F).rees) (Z.weighted F).shift
      (Relative.upstairs (Z.weightedCompact F hv hs) (Z.weightedTrace d F)) :=
  Relative.quotient_kernel _ _ _ (Z.weighted_kernel d F hv hs)

end Model

end BMSZ.AC
