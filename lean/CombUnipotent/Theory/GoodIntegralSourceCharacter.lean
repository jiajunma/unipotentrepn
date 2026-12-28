import CombUnipotent.Theory.GoodIntegralJetCompactOpen

/-! # Scalar equivariance from the normalized average -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional

variable {H S I Y₀ V : Type} [Group H] [TopologicalSpace H] [Group S]
  [TopologicalSpace Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}

theorem multiply_character (Q : Cosets P η θ) (s t : S) : θ (s*t) = θ s * θ t := by
  let y := η s⁻¹ * (1 : H)
  let x := η t⁻¹ * y
  have hy : pr y = pr 1 := Q.left _ _
  have hx : pr x = pr y := Q.left _ _
  have h₁ : θ (s*t) * P.C x 1 = 1 := by
    simpa only [x,y,mul_inv_rev,map_mul,mul_assoc] using Q.normalized (s*t) 1
  have hs : θ s * P.C y 1 = 1 := Q.normalized _ _
  have ht : θ t * P.C x y = 1 := Q.normalized _ _
  have h₂ : θ s * θ t * P.C x 1 = 1 := by
    rw [← P.cocycle x y 1 hx hy,mul_assoc,← mul_assoc (θ t),ht,one_mul,hs]
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h₁) (h₁.trans h₂.symm)

variable {D F L T J : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {B : H →* (D →L[ℝ] D)} [MeasurableSpace S] {ds : Measure S}
  {q : J → T → H} {v : F → H → ℂ} (Z : Source L B η ds θ q v)

include Z in
omit [IsUniformAddGroup F] [IsUniformAddGroup L] in
theorem averaged_character [MeasurableMul S] [ds.IsMulLeftInvariant] (Q : Cosets P η θ)
    (s : S) (f : F) (y : H) : θ s * v f (η s⁻¹ * y) = v f y := by
  obtain ⟨a,rfl⟩ := Z.onto f
  rw [Z.formula,Z.formula,← integral_const_mul,← integral_mul_left_eq_self
    (fun t ↦ θ t * Z.sample (y⁻¹ * η t) a) s]
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ by
    simp only [multiply_character Q,mul_inv_rev,map_inv,inv_inv,map_mul,mul_assoc]

end Directional

end BMSZ.Theory.GoodIntegral
