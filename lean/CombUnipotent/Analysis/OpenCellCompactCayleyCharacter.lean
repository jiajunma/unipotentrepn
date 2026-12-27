import CombUnipotent.Analysis.OpenCellCompactCayleyRadius

/-! # Characters depend smoothly on the determinant near the identity -/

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

include hk in
theorem near_axis (h : D.Central) :
    ∀ᶠ p in 𝓝 (1:P), ψ p = ψ (S.axis (S.radius p)) := by
  have ht : Tendsto (S.A ∘ S.normalized) (𝓝 1) (𝓝 D.eye) := by
    have hh := S.A_normal_cont.tendsto 1
    rwa [Function.comp_apply,normalized,one_mul,S.axis_spec,S.radius_one,neg_zero,Real.exp_zero,
      one_smul] at hh
  filter_upwards [ht.eventually (S.scalar_near (ψ.prod S.absDet) h)] with p hp
  have hx := S.scalar_trivial ψ hk (S.normalized p) (S.abs_normal p) hp
  have he : ψ (S.axis (-S.radius p)) * ψ (S.axis (S.radius p)) = 1 := by
    rw [← S.axis_mul ψ hk,neg_add_cancel,S.axis_one ψ hk]
  rw [normalized,map_mul] at hx
  calc
    ψ p = (ψ p * ψ (S.axis (-S.radius p))) * ψ (S.axis (S.radius p)) := by
      rw [mul_assoc,he,mul_one]
    _ = _ := by rw [hx,one_mul]

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

include hk in
theorem differentiable_radius (h : D.Central) (hc : Continuous ψ)
    {u : N → P} (hu : u 0 = 1) (hu' : ContinuousAt u 0)
    (hd : DifferentiableAt ℝ (S.radius ∘ u) 0) :
    DifferentiableAt ℝ (ψ ∘ u) 0 := by
  have hm := Cayley.smooth_add (ψ ∘ S.axis) (S.axis_cont ψ hk hc)
    (S.axis_one ψ hk) (S.axis_mul ψ hk)
  have ht : Tendsto u (𝓝 0) (𝓝 1) := hu ▸ hu'.tendsto
  exact ((hm _).comp 0 hd).congr_of_eventuallyEq (ht.eventually (S.near_axis ψ hk h))

theorem finite_derivative (h : D.Central) (hc : Continuous ψ)
    (hk : {x | S.T x = 1}.Finite)
    {u : N → P} (hu : u 0 = 1) (hu' : ContinuousAt u 0)
    (hd : DifferentiableAt ℝ (S.radius ∘ u) 0) :
    DifferentiableAt ℝ (ψ ∘ u) 0 := by
  let K := {x | S.T x = 1}
  have h₁ : (ψ ∘ u) 0 = 1 := by rw [Function.comp_apply,hu,map_one]
  let L : Subgroup P :=
    { carrier := K
      one_mem' := map_one S.T
      mul_mem' := by
        intro x y hx hy
        change S.T (x*y) = 1
        rw [map_mul,show S.T x = 1 from hx,show S.T y = 1 from hy,one_mul]
      inv_mem' := by
        intro x hx
        have he := map_mul S.T x x⁻¹
        rwa [mul_inv_cancel,map_one,show S.T x = 1 from hx,one_mul,eq_comm] at he }
  have : Finite L := hk.to_subtype
  let n := Nat.card L
  have kn (x) (hx : S.T x = 1) : (ψ^n) x = 1 := by
    have he : x ^ n = 1 := congrArg L.subtype (pow_card_eq_one' (x := (⟨x,hx⟩ : L)))
    rw [MonoidHom.pow_apply,← map_pow,he,map_one]
  apply Cayley.smooth_root h₁ (hc.continuousAt.comp hu') (n := n) Nat.card_pos
  have hc' : Continuous ⇑(ψ^n) := by
    simp_rw [show ⇑(ψ^n) = fun t ↦ ψ t ^ n by ext; simp [MonoidHom.pow_apply]]
    exact hc.pow _
  have hh := S.differentiable_radius (ψ^n) kn h hc' hu hu' hd
  simpa only [Function.comp_def,MonoidHom.pow_apply] using hh
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
