import CombUnipotent.Analysis.OpenCellCompactExtensionSplit

/-! # Transport of the infinitesimal factorization to all points of H -/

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

def curve (b : H →* J) (i : K →* J) (d : ℝ → K) (x : H) (t : ℝ) :=
  b x * i (d t) * (b x)⁻¹

def tangent (T : J →* ((U × D) →L[ℝ] (U × D))) (b : H →* J)
    (X₀ : (U × D) →L[ℝ] (U × D)) (x : H) :=
  T (b x) * X₀ * T (b x)⁻¹

namespace Splitting

def path (L : Splitting b c T B) (i : K →* J) (d : ℝ → K) (x : H) (t : ℝ) :=
  L.right (curve b i d x t) * x

omit [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace J] [IsTopologicalGroup J] in
theorem at_zero (b : H →* J) (i : K →* J) (hd : Direction d) (x : H) :
    curve b i d x 0 = 1 := by simp [curve,hd.zero]

omit [TopologicalSpace H] [IsTopologicalGroup H] in
theorem curve_cont (b : H →* J) (hi : Continuous i) (hd : Direction d) (x : H) :
    Continuous (curve b i d x) :=
  (continuous_const.mul (hi.comp hd.cont)).mul continuous_const

include L hi hd hv

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [IsTopologicalGroup H] in
theorem first (x : H) :
    HasDerivAt (fun t ↦ c (L.left (curve b i d x t))) (L.α (tangent T b X₀ x)) 0 ∧
    HasDerivAt (fun t ↦ B (L.right (curve b i d x t))) (L.β (tangent T b X₀ x)) 0 ∧
    HasDerivAt (fun t ↦ B (L.right (curve b i d x t))⁻¹) (-(L.β (tangent T b X₀ x))) 0 := by
  apply L.derivative _ _ (at_zero _ _ hd _) (curve_cont _ hi hd _).continuousAt
  simpa only [Function.comp_def,curve,tangent,map_mul] using!
    HasDerivAt.mul_const (𝕜 := ℝ) (HasDerivAt.const_mul (𝕜 := ℝ) (T (b x)) hv) (T (b x)⁻¹)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] [IsTopologicalGroup H] in
theorem graph_derivative (x : H) :
    HasDerivAt (fun t ↦ graph B (L.path i d x t))
      (L.β (tangent T b X₀ x) * B x,B x⁻¹ * -L.β (tangent T b X₀ x)) 0 := by
  obtain ⟨_,h,h'⟩ := L.first hi hd (hv := hv) x
  simpa only [path,graph,mul_inv_rev,map_mul] using!
    (HasDerivAt.mul_const (𝕜 := ℝ) h (B x)).prodMk
      (HasDerivAt.const_mul (𝕜 := ℝ) (B x⁻¹) h')

end Splitting
end Extension
end Compact
end BMSZ.Analysis.OpenCell
