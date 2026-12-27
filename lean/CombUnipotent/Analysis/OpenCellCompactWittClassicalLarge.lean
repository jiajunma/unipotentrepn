import CombUnipotent.Analysis.OpenCellCompactWittClassicalForms

/-! # The large parabolic is the stabilizer of the split plane -/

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

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

def fixes (t : R.G) := ∀ x z, ∃ y w, T t (plane p.Y x z) = plane p.Y y w

theorem on_plane {t} (h : p.fixes t) (x : D × Z) :
    T t (planeMap p.Y x) = planeMap p.Y (planeEnd p.Y T t x) := by
  obtain ⟨v,w,hw⟩ := h x.1 x.2
  change T t (plane p.Y x.1 x.2) =
    planeMap p.Y (planeProject p.Y (T t (plane p.Y x.1 x.2)))
  rw [hw,plane_left]
  rfl

theorem inverse {t} (h : p.fixes t) : p.fixes t⁻¹ := by
  have hi (u) : T t⁻¹ (T t u) = u := by
    rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.mul_def,← map_mul,
      inv_mul_cancel,map_one]
    rfl
  have hinj : Function.Injective (planeEnd p.Y T t) := by
    intro x y e
    have he := congrArg (T t⁻¹ ∘ planeMap p.Y) e
    simp only [Function.comp_apply,← p.on_plane h,hi] at he
    have hh := congrArg (planeProject p.Y) he
    change planeProject p.Y (plane p.Y x.1 x.2) = planeProject p.Y (plane p.Y y.1 y.2) at hh
    simpa only [plane_left] using hh
  intro x z
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hinj (x,z)
  refine ⟨w.1,w.2,?_⟩
  change T t⁻¹ (planeMap p.Y (x,z)) = planeMap p.Y w
  rw [← hw,← p.on_plane h,hi]

def large : Subgroup R.G where
  carrier := {t | p.fixes t}
  one_mem' x z := ⟨x,z,by rw [map_one]; rfl⟩
  mul_mem' := by
    intro t r ht hr
    change p.fixes (t*r)
    change p.fixes t at ht
    change p.fixes r at hr
    intro x z
    obtain ⟨y,w,hw⟩ := hr x z
    rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,hw]
    exact ht y w
  inv_mem' := fun h ↦ p.inverse h

theorem large_iff (t : R.G) :
    t ∈ p.large ↔ ∀ x z, ∃ y w, T t (plane p.Y x z) = plane p.Y y w := Iff.rfl

theorem diagonal : Diagonal p.Y p.large T F.j F.ι := p.splitCoordinates.diagonal p.large_iff

theorem closed_large : IsClosed (p.large : Set R.G) := p.diagonal.closed C₀.cont

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
