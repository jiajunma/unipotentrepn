import CombUnipotent.Analysis.OpenCellCompactExtensionTransport

/-! # First-order input at the identity suffices for the compact directions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
namespace Extension
variable {K : Type*} [Group K] {i : K →* J} {c : P →* ℂ}
variable [TopologicalSpace H] [TopologicalSpace J] [IsTopologicalGroup J] [IsTopologicalGroup H]
  {F : Type*} {W : F → H → ℂ}
variable {d : ℝ → K} [TopologicalSpace K]
  (M : Diagonal Y P T a b) (L : Splitting b c T B)
  (hi : Continuous i) (hd : Direction d)
  {X₀ : (U × D) →L[ℝ] (U × D)} (hv : HasDerivAt (fun t ↦ T (i (d t))) X₀ 0)

namespace Splitting
include L M hi hd hv

omit [FiniteDimensional ℝ Z] in
theorem section_path (h : Derived B W) (z : F) :
    ∃ g, Jet (generators B) (Set.range W) g ∧ Differential (L.path i d) (W z) g := by
  obtain ⟨N,hN,hz⟩ := h z
  have ht : Algebraic (generators B) (tangent T b X₀) := conjugate M X₀
  have hjet (X) : Jet (generators B) (Set.range W) (fun y ↦ N y X) := by
    obtain ⟨u,hu⟩ := hN X
    exact Jet.section' ⟨u,funext (fun y ↦ (hu y).symm)⟩
  refine ⟨_,((inverse B).mul ((ht.map L.β).mul (direct B))).apply N hjet,fun x ↦ ?_⟩
  let γ := fun t ↦ x⁻¹ * (L.right (curve b i d x t) * x)
  have hγ : γ 0 = 1 := by simp [γ,at_zero b i hd,L.right_one]
  have hc : ContinuousAt γ 0 := by
    have ht : ContinuousAt (fun t ↦ L.right (curve b i d x t)) 0 :=
      (show ContinuousAt L.right (curve b i d x 0) from
        (at_zero b i hd x).symm ▸ L.cont).comp (curve_cont b hi hd x).continuousAt
    exact continuousAt_const.mul (ht.mul continuousAt_const)
  have he : HasDerivAt (B ∘ γ) (B x⁻¹*(L.β (tangent T b X₀ x)*B x)) 0 := by
    have h' := (L.first hi hd hv x).2.1
    simpa only [γ,Function.comp_def,map_mul] using!
      HasDerivAt.const_mul (𝕜 := ℝ) (B x⁻¹) (HasDerivAt.mul_const (𝕜 := ℝ) h' (B x))
  simpa only [γ,mul_inv_cancel_left,path] using hz x γ _ hγ hc he

omit [FiniteDimensional ℝ Z] in
theorem toFirst (h : Derived B W) :
    Nonempty (First b c i (generators B) (Set.range W) d) := by
  have ht : Algebraic (generators B) (tangent T b X₀) := conjugate M X₀
  refine ⟨⟨fun x t ↦ L.left (curve b i d x t),L.path i d,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    have hc := (curve_cont b hi hd x).tendsto' _ _ (at_zero b i hd x)
    filter_upwards [hc.eventually L.factor] with t he
    have e := congrArg (· * b x) he
    simpa only [curve,inv_mul_cancel_right,map_mul,path,mul_assoc,inv_mul_cancel, mul_one] using e
  · intro x
    rw [at_zero b i hd,L.left_one]
  · intro x
    simp only [path,at_zero b i hd,L.right_one,one_mul]
  · exact ⟨_,ht L.α,fun x ↦ (L.first hi hd hv x).1⟩
  · rintro _ ⟨N,rfl⟩
    have h₁ := ht.map L.β
    refine ⟨_,((h₁.mul (direct B)).pair ((inverse B).mul h₁.neg)) N,fun x ↦ ?_⟩
    exact N.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (L.graph_derivative hi hd hv x)
  · rintro _ ⟨z,rfl⟩
    exact L.section_path M hi hd hv h z

end Splitting

end Extension
end Compact
end BMSZ.Analysis.OpenCell
