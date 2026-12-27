import CombUnipotent.Analysis.OpenCellCompactExtensionLinear

/-! # The normalized scalar character on the ambient plane -/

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
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Extension
variable {K : Type*} [Group K] {i : K →* J} {c : P →* ℂ}

def planeBlock (Y : Gram.Witt Q A B Z) :
    ((U × D) →L[ℝ] (U × D)) →L[ℝ] ((U × Z) →L[ℝ] (U × Z)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M ↦ (planeProject Y).toContinuousLinearMap.comp
      (M.comp (planeMap Y).toContinuousLinearMap)
    map_add' := fun _ _ ↦ by ext <;> simp
    map_smul' := fun _ _ ↦ by ext <;> simp }

omit [FiniteDimensional ℝ U] in
theorem plane_retract (Y : Gram.Witt Q A B Z) (x : U × Z) :
    planeProject Y (planeMap Y x) = x := plane_left _ _ _

variable (M : Diagonal Y P T a b)
include M

theorem plane_realize (t : P) (x : U × Z) :
    T t (planeMap Y x) = planeMap Y (planeBlock Y (T t) x) := by
  obtain ⟨u,z,e⟩ := (M.flag t).mp t.prop x.1 x.2
  change T t (plane Y x.1 x.2) = planeMap Y (planeProject Y (T t (plane Y x.1 x.2)))
  rw [e,plane_left]
  rfl

def planeAction (M : Diagonal Y P T a b) : P →* ((U × Z) →L[ℝ] (U × Z)) where
  toFun := fun t ↦ planeBlock Y (T t)
  map_one' := by
    rw [Subgroup.coe_one,map_one]
    exact ContinuousLinearMap.ext (plane_retract Y)
  map_mul' := by
    intro s t
    apply ContinuousLinearMap.ext
    intro x
    change planeProject Y (T ↑(s*t) (planeMap Y x)) =
      planeProject Y (T s (planeMap Y (planeBlock Y (T t) x)))
    rw [Subgroup.coe_mul,map_mul,← plane_realize M t]
    rfl

theorem scalar_polynomial {d : ℝ}
    (hc : ∀ t : P, ‖c t‖ = |(planeEnd Y T t).det| ^ d) :
    Packing.Polynomial T P.subtype c :=
  polynomial_det (M := planeAction M) (planeBlock Y) (fun _ ↦ rfl) d hc

end Extension
end Compact
end BMSZ.Analysis.OpenCell
