import CombUnipotent.Analysis.PositiveBridge
import Mathlib.Analysis.InnerProductSpace.Completion

/-! # Hilbert completion of a smooth invariant form -/

noncomputable section
namespace BMSZ.Analysis.Positive
open scoped InnerProductSpace ComplexConjugate

open UniformSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {π : G →* (E →L[ℂ] E)} {A : Form E}

namespace UnitaryForm

/-- The completion has its own topology, independent of the given topology on E. -/
structure Space (A : Form E) where
  H : Type u
  [normed : NormedAddCommGroup H]
  [ip : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  embed : E →ₗ[ℂ] H
  dense : DenseRange embed
  pair : ∀ x y, inner ℂ (embed x) (embed y) = A x y

attribute [instance] Space.normed Space.ip Space.complete

variable (U : UnitaryForm (fun g ↦ π g) A)

include U in
omit [TopologicalSpace G] in
theorem nonneg (x : E) : 0 ≤ (A x x).re := by
  by_cases he : x = 0
  · simp [he]
  exact (U.positive x he).le

@[instance_reducible]
def core (U : UnitaryForm (fun g ↦ π g) A) : InnerProductSpace.Core ℂ E where
  inner x y := A x y
  conj_inner_symm := U.hermitian
  re_inner_nonneg := U.nonneg
  add_left x y z := by rw [map_add,LinearMap.add_apply]
  smul_left x y r := by rw [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
  definite x hx := Classical.byContradiction fun hn ↦
    (U.positive x hn).ne' (by change A x x = 0 at hx; simp [hx])

def space (U : UnitaryForm (fun g ↦ π g) A) : Space A := by
  letI : InnerProductSpace.Core ℂ E := U.core
  letI : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ E := InnerProductSpace.ofCore U.core.toCore
  refine ⟨Completion E,Completion.toComplₗᵢ.toLinearMap,Completion.denseRange_coe,?_⟩
  intro x y
  exact Completion.inner_coe (𝕜 := ℂ) x y

omit [TopologicalSpace E] in
theorem Space.norm (D : Space A) (x : E) : ‖D.embed x‖^2 = (A x x).re := by
  rw [← D.pair]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

include U in
omit [TopologicalSpace G] in
theorem Space.continuous [IsTopologicalAddGroup E] (D : Space A) : Continuous D.embed := by
  refine continuous_iff_continuousAt.mpr fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hc : Continuous fun y ↦ Real.sqrt (A (y-x) (y-x)).re :=
    (Complex.continuous_re.comp (U.continuous.comp
      ((continuous_id.sub continuous_const).prodMk (continuous_id.sub continuous_const)))).sqrt
  simp only [← D.norm,Real.sqrt_sq (norm_nonneg _)] at hc
  simp only [map_sub] at hc
  simpa only [sub_self,norm_zero] using hc.tendsto x

def equivalence (π : G →* (E →L[ℂ] E)) (g : G) : E ≃ₗ[ℂ] E :=
  LinearEquiv.ofLinearMap (π g).toLinearMap (π g⁻¹).toLinearMap
    (congrArg ContinuousLinearMap.toLinearMap (show π g * π g⁻¹ = 1 by rw [← map_mul,mul_inv_cancel,map_one]))
    (congrArg ContinuousLinearMap.toLinearMap (show π g⁻¹ * π g = 1 by rw [← map_mul,inv_mul_cancel,map_one]))

variable [IsTopologicalAddGroup E]

def bridge (U : UnitaryForm (fun g ↦ π g) A) (h : ∀ x, Continuous fun g ↦ π g x) :
    Bridge G E U.space.H where
  embed := U.space.embed
  dense := U.space.dense
  op := equivalence π
  one x := by change π 1 x = x; rw [map_one]; rfl
  mul g k x := by change π (g*k) x = _; rw [map_mul]; rfl
  norm g x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [U.space.norm,U.space.norm]
    exact congrArg Complex.re (U.invariant g x x)
  cont x := (Space.continuous U U.space).comp (h x)

theorem coeff_eq (h : ∀ x, Continuous fun g ↦ π g x) (x y : E) (g : G) :
    coeff (U.bridge h).act (U.space.embed x) (U.space.embed y) g = A x (π g y) :=
  ((U.bridge h).coefficient x y g).trans (U.space.pair x (π g y))

end UnitaryForm
end BMSZ.Analysis.Positive
