import CombUnipotent.Howe.CreationSpan
import CombUnipotent.Analysis.NativeNormal
import CombUnipotent.Analysis.NativeRotation

/-!
# Realizing the pure invariant quadratics as raising symbols

The chart identifies the minus phase with polynomial coordinates.
Use the two trace moment maps in the existing normal-order formulas.
The source coordinate has a minus sign, while the target has a plus
sign. The remaining operator sends degree d to degrees at most d.
-/

noncomputable section
namespace BMSZ.Howe
open Module MvPolynomial ClassicalSpace
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Fock

variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]

def Leading (β : (ι → ℂ) →ₗ[ℂ] E) (D : End ℂ (Pol ι)) (q : E → ℂ) : Prop :=
  ∃ r : Pol ι, IsHomogeneous r 2 ∧ (∀ z, eval z r = q (β z)) ∧
    ∀ d (p : Slot ι d), (D p.val - r * p.val).totalDegree ≤ d

theorem tail_leading {β : (ι → ℂ) →ₗ[ℂ] E} {q : E → ℂ}
    (T : Tail ι) {r : Pol ι} (hr : IsHomogeneous r 2) (he : ∀ z, eval z r = q (β z)) :
    Leading β (T.op r) q := by
  refine ⟨r, hr, he, fun d p ↦ ?_⟩
  rw [Tail.op_apply, add_sub_cancel_left]
  exact T.degree d p

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
  {α : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  (c : Chart C D α β) (R : Oscillator C D β)
  (ho : LinearMap.range β = C.polarization D) {q : (V →ₗ[ℂ] W) → ℂ}

include ho

theorem leading_source (hq : q ∈ invariant (C.preHowe W) 2) :
    ∃ u : Coordinate W, Leading β (c.onSource R u) q := by
  let _ := (pullback α β).toAlgebra
  have hα : algebraMap (Poly W) (Pol ι) = pullback α β := rfl
  obtain ⟨A, _, he⟩ := pure_post c.dual (z := -Complex.I) (by simp) hq
  let u : Coordinate W := -C.d • (LinearMap.trace ℂ W).comp (LinearMap.llcomp ℂ W W W A)
  obtain ⟨T, ht⟩ := Oscillator.source c ho hα u
    (R.derived_covariance c.dual ho C.g.zero_mem (traceDirection D u).prop.1)
  refine ⟨u, ?_⟩
  rw [Chart.onSource, ht]
  refine tail_leading T ((of_pullback α β hα).homogeneous u).neg ?_
  intro z
  rw [map_neg, c.eval_source hα, he _ ((C.mem_polarization_iff_eigen D _).mp (c.polarized z))]
  change -(-C.d * LinearMap.trace ℂ W (A.comp (C.momentRight D (β z)))) =
    C.homB D (β z) (A.comp (β z))
  rw [neg_mul, neg_neg, homB_apply, LinearMap.trace_comp_comm' (A.comp (β z))]
  rfl

theorem leading_target (hq : q ∈ invariant (D.postHowe V) 2) :
    ∃ u : Coordinate V, Leading β (c.onTarget R u) q := by
  let _ := (pullback β α).toAlgebra
  have hβ : algebraMap (Poly V) (Pol ι) = pullback β α := rfl
  obtain ⟨B, _, he⟩ := pure_pre c.dual (z := -Complex.I) (by simp) hq
  let u : Coordinate V := C.d • (LinearMap.trace ℂ V).comp
    ((LinearMap.llcomp ℂ V V V).flip B)
  obtain ⟨T, ht⟩ := Oscillator.target c ho hβ u
    (R.derived_covariance c.dual ho (traceDirection C u).prop.1 D.g.zero_mem)
  refine ⟨u, ?_⟩
  rw [Chart.onTarget, ht]
  refine tail_leading T ((of_pullback β α hβ).homogeneous u) ?_
  intro z
  rw [c.eval_creation hβ, he _ ((C.mem_polarization_iff_eigen D _).mp (c.polarized z))]
  rfl

end BMSZ.Howe
