import CombUnipotent.Analysis.OpenCellCompactCoordinatesEmbeddings

/-! # The compact block inclusion from the orthogonal complement -/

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

open ContinuousLinearMap

omit [FiniteDimensional ℝ Z] in
include a in
theorem maps_compact {g : A.G} (hg : g ∈ A.native.K) : m₀ g ∈ U.native.K := by
  let u := adjoint Y.j.toContinuousLinearMap
  let v := fun x ↦ x - Y.j (u x)
  have h₁ (x : D') (w : D) : ⟪v x,Y.j w⟫_ℝ = 0 := by
    rw [show v x = _ from rfl,inner_sub_left,Y.j.inner_map_map]
    exact sub_eq_zero.mpr (adjoint_inner_left Y.j.toContinuousLinearMap w x).symm
  have h₂ (x : D') (w : D) : ⟪Y.j w,v x⟫_ℝ = 0 := by rw [real_inner_comm,h₁]
  have h₃ (x y : D) : ⟪A₀ g x,A₀ g y⟫_ℝ = ⟪x,y⟫_ℝ :=
    (C.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) a.metric₁ g).mp hg x y
  apply (C'.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) a.metric₂ _).mpr
  intro x y
  rw [show B₀ (m₀ g) = _ from (extend_action Y g).symm,extend_apply,extend_apply]
  change ⟪Y.j (A₀ g (u x)) + v x,Y.j (A₀ g (u y)) + v y⟫_ℝ = ⟪x,y⟫_ℝ
  have hh (z) : Y.j (u z) + v z = z := add_sub_cancel ..
  conv_rhs => rw [← hh x,← hh y]
  simp only [inner_add_left,inner_add_right,h₁,h₂,Y.j.inner_map_map,h₃]

def inclusion (a : F.SplitCoordinates C C' C₀ W k) : A.native.K →* U.native.K :=
  (m₀.comp A.native.K.subtype).codRestrict U.native.K (fun g ↦ a.maps_compact g.prop)

omit [FiniteDimensional ℝ Z] in
theorem stabilizers (a : F.SplitCoordinates C C' C₀ W k)
    (hflag : ∀ h, (∀ z, ∃ w, B₀ h (Y.l z) = Y.l w) → h ∈ Q.P) :
    Stabilizers Y A.native.K.subtype a.inclusion where
  flag := hflag
  compact g h := by
    obtain ⟨e,he⟩ := h
    refine ⟨⟨g,(C.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) a.metric₁ g).mpr ?_⟩,rfl⟩
    intro x y
    rw [he,he,e.inner_map_map]
  inclusion _ := rfl

end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
