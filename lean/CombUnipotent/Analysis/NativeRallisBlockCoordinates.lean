import CombUnipotent.Analysis.NativeRallisBlockFrame

/-! # Unrestricted doubling coordinates on a prescribed block system -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
namespace NativeDecomposition
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {m₀ : A.G →* U.G}
  {F : BlockRow A U R s}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {r : ℕ} (a : NativeDecomposition A U r)
  (h₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re)
  (h₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re)
  (he : ∀ x, C₀.e x = (C.e (F.d.space.e x).1,C'.e (F.d.space.e x).2))

def blockFrame (h₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re)
    (h₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re)
    (he : ∀ x, C₀.e x = (C.e (F.d.space.e x).1,C'.e (F.d.space.e x).2))
    (hs : U.sig.dim = A.sig.dim + 2*r) :
    BlockFrame C C' C₀ F (a.flagReal C') where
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
open Polar.Lie Classification
open OpenCell.Compact.Wallach
open scoped InnerProductSpace
namespace BlockRow
open NativeCoordinates
variable {s : Kind}
  (F : BlockRow A U R s)

/-- A real coordinate choice on the two ends and a null flag in the
orthogonal complement of the middle summand. -/
structure Coordinates (F : BlockRow A U R s) where
  first : Metric A
  second : Metric U
  split : NativeDecomposition A U (U.sig.p - A.sig.p)
  size : U.sig.dim = A.sig.dim + 2 * (U.sig.p - A.sig.p)

def coordinates (h : Block.FlagRank A.sig U.sig (U.sig.p - A.sig.p)) :
    F.Coordinates :=
  ⟨standard A,standard U,Classical.choice (Block.exists_decomposition h),h.target⟩

namespace Coordinates
variable {F} (u : F.Coordinates)

def sum : R.V ≃ₗ[ℝ] u.first.Y × u.second.Y :=
  (F.d.space.e.restrictScalars ℝ).trans (u.first.e.prodCongr u.second.e)

def C₀ := NativeCoordinates.coordinates (S := A) u.first.e
def C₂ := NativeCoordinates.coordinates (S := U) u.second.e
def C₃ := NativeCoordinates.coordinates (S := R) u.sum

def frame : BlockFrame u.C₀ u.C₂ u.C₃ F (u.split.flagReal u.C₂) :=
  u.split.blockFrame _ _ _ u.first.metric u.second.metric (fun _ ↦ rfl) u.size

end Coordinates

end BlockRow
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
