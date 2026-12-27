import CombUnipotent.Analysis.OpenCellCompactFrameDecomposition

/-! # Transport of a split complement into the real metrics -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
namespace NativeDecomposition
variable {r : ℕ} (a : NativeDecomposition A U r)
  (h₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re)
  (h₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re)
  (he : ∀ x, C₀.e x = (C.e ((F.d k).space.e x).1,C'.e ((F.d k).space.e x).2))

def flagReal : Submodule ℝ D' :=
  (C'.e.toLinearMap.comp (a.flag.subtype.restrictScalars ℝ)).range

omit [FiniteDimensional ℝ D'] in
theorem flagReal_rank : Module.finrank ℝ (a.flagReal C') = 2*r := by
  unfold flagReal
  have h : Function.Injective (C'.e.toLinearMap.comp (a.flag.subtype.restrictScalars ℝ)) :=
    fun x y h ↦ Subtype.ext (C'.e.injective h)
  rw [LinearMap.finrank_range_of_inj h,← Module.finrank_mul_finrank ℝ ℂ,
    Complex.finrank_real_complex,a.rank]

def middleReal (h₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re)
    (h₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re) : D →ₗᵢ[ℝ] D' :=
  let f := C'.e.toLinearMap.comp ((a.j.restrictScalars ℝ).comp C.e.symm.toLinearMap)
  have hi (x y) : ⟪f x,f y⟫_ℝ = ⟪x,y⟫_ℝ := by
    change ⟪C'.e (a.j (C.e.symm x)),C'.e (a.j (C.e.symm y))⟫_ℝ = _
    rw [h₂,a.metric,← h₁,C.e.apply_symm_apply,C.e.apply_symm_apply]
  f.isometryOfInner hi

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] in
theorem middleReal_apply (x) :
    a.middleReal C C' h₁ h₂ (C.e x) = C'.e (a.j x) := by
  change C'.e (a.j (C.e.symm (C.e x))) = _
  rw [C.e.symm_apply_apply]

def frame (h₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re)
    (h₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re)
    (he : ∀ x, C₀.e x = (C.e ((F.d k).space.e x).1,C'.e ((F.d k).space.e x).2))
    (hs : U.sig.dim = A.sig.dim + 2*r) :
    NativeFrame C C' C₀ F k (a.flagReal C') where
  j := a.middleReal C C' h₁ h₂
  l := (a.flagReal C').subtypeₗᵢ
  decomposition := he
  metric₁ := h₁
  metric₂ := h₂
  size := by rw [C'.rank,C.rank,a.flagReal_rank,hs]; omega
  orth := by
    rintro ⟨_,z,rfl⟩ u
    obtain ⟨x,rfl⟩ := C.e.surjective u
    change ⟪C'.e z,a.middleReal C C' h₁ h₂ (C.e x)⟫_ℝ = _
    rw [a.middleReal_apply,h₂,a.orth _ z.prop]
    rfl
  null := by
    rintro ⟨_,z,rfl⟩ ⟨_,w,rfl⟩
    change C'.realForm (C'.e z) (C'.e w) = _
    rw [C'.realForm_apply h₂,a.null _ z.prop _ (a.stable _ w.prop)]
    rfl
  pair := by
    intro u v
    obtain ⟨x,rfl⟩ := C.e.surjective u
    obtain ⟨y,rfl⟩ := C.e.surjective v
    rw [a.middleReal_apply,a.middleReal_apply,C'.realForm_apply h₂,C.realForm_apply h₁,
      a.real,a.form]
  middle_op := by
    intro i u
    obtain ⟨x,rfl⟩ := C.e.surjective u
    rw [a.middleReal_apply,C'.basic_apply,C.basic_apply,a.middleReal_apply]
    cases i
    · exact congrArg C'.e (map_smul a.j Complex.I x).symm
    · exact congrArg C'.e (a.real x)
  flag_op := by
    rintro i ⟨_,z,rfl⟩
    have hz : MatrixCoordinates.generator U i z ∈ a.flag := by
      cases i
      · exact a.flag.smul_mem Complex.I z.prop
      · exact a.stable z z.prop
    exact ⟨⟨_,⟨⟨_,hz⟩,rfl⟩⟩,C'.basic_apply i z⟩

end NativeDecomposition
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
