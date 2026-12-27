import CombUnipotent.Analysis.OpenCellCompactCoordinatesFull

/-! # Compatible defining coordinates in the orthogonal decomposition -/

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

/-- Entrywise coordinate identities for the two forms, two positive metrics
and the shared auxiliary operators on the two summands. -/
structure SplitCoordinates : Prop where
  decomposition : ∀ x, C₀.e x =
    (C.e ((F.d k).space.e x).1,C'.e ((F.d k).space.e x).2)
  source : ∀ x y, W.u (C.e x) (C.e y) = (A.space.B x (A.space.J y)).re
  target : ∀ x y, W.d (C'.e x) (C'.e y) = (U.space.B x (U.space.J y)).re
  metric₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re
  metric₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re
  imag : ∃ n, (∀ x, W.a n (C.e x) = C.e (Complex.I • x)) ∧
    ∀ x, W.b n (C'.e x) = C'.e (Complex.I • x)
  real : ∃ n, (∀ x, W.a n (C.e x) = C.e (A.space.J x)) ∧
    ∀ x, W.b n (C'.e x) = C'.e (U.space.J x)

namespace SplitCoordinates

variable {C C' C₀ W F k} (a : F.SplitCoordinates C C' C₀ W k)

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem forms :
    C₀.Forms (fun x y ↦ W.d x.2 y.2 - W.u x.1 y.1) W.extra := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [a.decomposition,a.decomposition,a.target,a.source,(F.d k).space.form,(F.d k).space.real]
    simp [ClassicalSpace.opposite]
    ring
  · obtain ⟨j,h₁,h₂⟩ := a.imag
    refine ⟨j,fun x ↦ ?_⟩
    rw [a.decomposition,a.decomposition,map_smul]
    exact Prod.ext (h₁ _) (h₂ _)
  · obtain ⟨j,h₁,h₂⟩ := a.real
    refine ⟨j,fun x ↦ ?_⟩
    rw [a.decomposition,a.decomposition,(F.d k).space.real]
    exact Prod.ext (h₁ _) (h₂ _)

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem metric : C₀.Metric (fun x y ↦ euclidean D D' x y) := by
  intro x y
  rw [a.decomposition,a.decomposition]
  change ⟪C.e _,C.e _⟫_ℝ + ⟪C'.e _,C'.e _⟫_ℝ = _
  rw [a.metric₁,a.metric₂,ClassicalSpace.h,ClassicalSpace.h,ClassicalSpace.h,
    (F.d k).space.form,(F.d k).space.quarter,(F.d k).space.real]
  simp [ClassicalSpace.opposite]

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem right : C'.Forms W.d W.b := by
  obtain ⟨i,_,hi⟩ := a.imag
  obtain ⟨j,_,hj⟩ := a.real
  exact ⟨a.target,⟨i,hi⟩,j,hj⟩

end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
