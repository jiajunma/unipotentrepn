import CombUnipotent.Analysis.OpenCellCompactCoordinatesFixed

/-! # The two commuting block actions and the Siegel stabilizer -/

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

open scoped InnerProductSpace
open Symplectic.Two
open OpenCell Induction Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)
variable {s : Kind} {xs : DualPart} {q : Signs}
  {S₀ : Type*} [Group S₀] {η : S₀ →* U.G} {m₀ : A.G →* U.G}
  {Z I V : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup V] [Module ℂ V]
  {Q : Gram.Parabolic m₀ η U.native.K.subtype} {Y : Gram.Witt Q A₀ B₀ Z}
  (W : Diagonal.Forms Y T I) (M : Hyperbolic.Space W.b)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y) (E : (W.planeDatum M hj).Paper V)
  {P : Subgroup R.G}
namespace Family
variable (F : Family A U R s xs q) (k : Cases s xs)
  (D₀ : Diagonal Y P T F.j F.ι)

namespace SplitCoordinates
variable {C C' C₀ W F k} (a : F.SplitCoordinates C C' C₀ W k)

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem action (g : A.G) (h : U.G) (x : D × D') :
    T (F.j g * F.ι h) x = (A₀ g x.1,B₀ h x.2) := by
  let d := F.d k
  obtain ⟨v,rfl⟩ := C₀.e.surjective x
  have he : F.j g * F.ι h = d.j g * d.ι h := by rw [← F.left k,← F.right k]
  rw [he,C₀.action,a.decomposition]
  let v' : R.V := (R.native.defining.data.rep (d.j g * d.ι h)).val v
  exact (a.decomposition v').trans
    ((congrArg (fun x : A.V × U.V ↦ (C.e x.1,C'.e x.2)) (d.diagonal g h v)).trans
      (Prod.ext (C.action g _).symm (C'.action h _).symm))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include a in
theorem diagonal
    (hP : ∀ t, t ∈ P ↔ ∀ u z, ∃ u' z', T t (plane Y u z) = plane Y u' z') :
    Diagonal Y P T F.j F.ι := by
  refine ⟨fun g u v ↦ ?_,fun h u v ↦ ?_,hP,fun g h ↦ ?_⟩
  · have he := a.action g 1 (u,v)
    rw [map_one,mul_one,map_one] at he
    exact he
  · have he := a.action 1 h (u,v)
    rw [map_one,one_mul,map_one] at he
    exact he
  · have he := (F.d k).blocks.commute (F.phase k).large.standard.line
      (F.phase k).source.standard.line (F.d k).signature (F.phase k).large.standard.faithful g h
    rwa [F.left,F.right] at he

end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
