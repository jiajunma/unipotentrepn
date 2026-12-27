import CombUnipotent.Analysis.OpenCellCompactOrbitMinor

/-! # Transversality to the first summand of the doubled space -/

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
namespace Diagonal
variable {I : Type*}

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
def first (Y : Gram.Witt Q A B Z) (T : J →* ((U × D) →L[ℝ] (U × D))) (t : J) :
    U × Z →ₗ[ℝ] U :=
  (LinearMap.fst ℝ U D).comp ((T t).toLinearMap.comp (planeMap Y))

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
def second (Y : Gram.Witt Q A B Z) (T : J →* ((U × D) →L[ℝ] (U × D))) (t : J) :
    U × Z →ₗ[ℝ] D :=
  (LinearMap.snd ℝ U D).comp ((T t).toLinearMap.comp (planeMap Y))

def minor (Y : Gram.Witt Q A B Z) (T : J →* ((U × D) →L[ℝ] (U × D))) (t : J) : ℝ :=
  LinearMap.det ((first Y T t).comp (LinearMap.inl ℝ U Z))

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem minor_one (Y : Gram.Witt Q A B Z) (T : J →* ((U × D) →L[ℝ] (U × D))) :
    minor Y T 1 = 1 := by
  have e : (first Y T 1).comp (LinearMap.inl ℝ U Z) = LinearMap.id := by
    ext x
    change (T 1 (plane Y x 0)).1 = x
    rw [map_one]; rfl
  rw [minor,e,LinearMap.det_id]

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem minor_cont [TopologicalSpace J] (Y : Gram.Witt Q A B Z) (h : Continuous T) :
    Continuous (minor Y T) := by
  let r := (ContinuousLinearMap.id ℝ U).prod Y.j.toContinuousLinearMap
  have hc : Continuous fun t ↦ (ContinuousLinearMap.fst ℝ U D).comp ((T t).comp r) :=
    continuous_const.clm_comp (h.clm_comp continuous_const)
  have e (t) : (first Y T t).comp (LinearMap.inl ℝ U Z) =
      ((ContinuousLinearMap.fst ℝ U D).comp ((T t).comp r)).toLinearMap := by
    ext x
    change (T t (plane Y x 0)).1 = (T t (x,Y.j x)).1
    simp only [plane,map_zero,add_zero]
  exact (ContinuousLinearMap.continuous_det.comp hc).congr
    (fun t ↦ (congrArg LinearMap.det (e t)).symm)

omit [FiniteDimensional ℝ Z] in
theorem finite_minor {K : Type*} [Group K] (i : K →* J)
    (Y : Gram.Witt Q A B Z) (T : J →* ((U × D) →L[ℝ] (U × D))) :
    FiniteKernel (fun k ↦ Complex.ofReal (minor Y T (i k))) :=
  finite_det (T.comp i) (LinearMap.fst ℝ U D) ((planeMap Y).comp (LinearMap.inl ℝ U Z))

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] in
theorem first_onto {t : J} (h : minor Y T t ≠ 0) :
    Function.Surjective (first Y T t) := by
  let e := LinearMap.equivOfDetNeZero ((first Y T t).comp (LinearMap.inl ℝ U Z)) h
  intro u
  exact ⟨(e.symm u,0),e.apply_symm_apply _⟩

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] in
theorem first_injective {t : J} (h : minor Y T t ≠ 0) {u v : U}
    (e : first Y T t (u,0) = first Y T t (v,0)) : u = v :=
  (LinearMap.equivOfDetNeZero ((first Y T t).comp (LinearMap.inl ℝ U Z)) h).injective e

end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
