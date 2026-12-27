import CombUnipotent.Analysis.IntegralFockLocal
import CombUnipotent.Analysis.IntegralFockWeak

/-! # Adjoint action on the coordinate curves and their weak derivatives -/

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

open Filter Topology

def adjointLine (k : D.K) (i : Schrodinger.Index C) (t : ℝ) :=
  (k:G) * (D.paths hf).line i t * (k:G)⁻¹

theorem adjoint_deriv (k : D.K) (i) :
    HasDerivAt (D.represent ∘ D.adjointLine hf k i)
      (D.represent k * directions i * D.represent (k:G)⁻¹) 0 := by
  simp only [Function.comp_def,adjointLine,map_mul]
  exact ((D.paths_strict hf i).hasDerivAt.const_mul _).mul_const _

private theorem adjoint_chart (k : D.K) (i) :
    DifferentiableAt ℝ (D.differenceCoord ∘ D.adjointLine hf k i) 0 := by
  have he (t) : (D.adjointLine hf k i t)⁻¹ = D.adjointLine hf k i (-t) := by
    simp only [adjointLine,mul_inv_rev,inv_inv,((D.axes hf).axis i).inverse,mul_assoc]
  have hd := (D.adjoint_deriv hf k i).differentiableAt
  have hh := hd
  rw [← neg_zero] at hh
  have hh' := hh.comp (0:ℝ) differentiableAt_id.neg
  simp only [Function.comp_def,differenceCoord,he]
  exact ((readMatrix C).differentiableAt.comp 0 (hd.sub hh')).const_smul (1/4:ℝ)

theorem adjoint_word [IsTopologicalGroup H] (k : D.K) (i) :
    ∃ (u : ℝ → Room C) (v : Room C), u 0 = 0 ∧ HasDerivAt u v 0 ∧
      (D.pal hf ∘ u) =ᶠ[𝓝 0] D.adjointLine hf k i := by
  refine D.pal_curve hf ?_ ?_ ?_ (D.adjoint_chart hf k i)
  · rw [adjointLine,((D.axes hf).axis i).zero,mul_one,mul_inv_cancel]
  · exact ((continuous_const.mul ((D.axes hf).axis i).cont).mul continuous_const).continuousAt
  · exact fun t ↦ D.anti_conj k (D.axis_anti hf i t)

theorem adjoint_tangent (k : D.K) (i) {u : ℝ → Room C} {v : Room C}
    (hu : u 0 = 0) (hv : HasDerivAt u v 0)
    (he : (D.pal hf ∘ u) =ᶠ[𝓝 0] D.adjointLine hf k i) :
    ∑ j, ((v j : ℂ) + v j) • (vectors C j).val =
      D.definingOp k * (vectors C i).val * D.definingOp (k:G)⁻¹ := by
  have h := (D.pal_strict hf).hasFDerivAt
  rw [← hu] at h
  have hp := h.comp_hasDerivAt (0:ℝ) hv
  have ht := (D.adjoint_deriv hf k i).congr_of_eventuallyEq
    (show (fun t ↦ D.represent (D.pal hf (u t))) =ᶠ[𝓝 0] D.represent ∘ D.adjointLine hf k i from
      he.fun_comp D.represent)
  have hx : tangentMap C v + tangentMap C v =
      D.represent k * directions i * D.represent (k:G)⁻¹ := hp.unique ht
  rw [tangentMap_apply] at hx
  apply (matrices C).injective
  simp only [add_smul,Complex.coe_smul,Finset.sum_add_distrib,map_add,map_sum,map_smul,
    map_mul (matrices C)]
  exact hx

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {r : G →* (X →L[ℂ] X)} (F : Differential (D.paths hf) r)
  (hc : ∀ x, Continuous fun g ↦ r g x)

include hc in
theorem adjoint_line [IsTopologicalGroup H] [SeparatingDual ℂ X] (k : D.K) (i) :
    ∃ b : Schrodinger.Index C → ℂ,
      (∑ j, b j • (vectors C j).val) = D.definingOp k * (vectors C i).val * D.definingOp (k:G)⁻¹ ∧
      ∀ x, r k (F.atLine i x) = ∑ j, b j • F.atLine j (r k x) := by
  obtain ⟨u,v,hu,hv,he⟩ := D.adjoint_word hf k i
  refine ⟨_,D.adjoint_tangent hf k i hu hv he,fun x ↦ ?_⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have h := D.weak_pal hf F hc hu hv (r k x) L
  apply (F.deriv i x (L.comp (r k))).unique
  apply h.congr_of_eventuallyEq
  filter_upwards [he] with t ht
  change L (r k (r ((D.paths hf).line i t) x)) = L (r ((D.pal hf ∘ u) t) (r k x))
  rw [ht,adjointLine]
  have hmul (g h) : r g (r h x) = r (g*h) x := by rw [map_mul]; rfl
  rw [hmul,hmul,inv_mul_cancel_right]

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
