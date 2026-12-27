import CombUnipotent.Analysis.OpenCellCompactConjugateSpan

/-! # Lifting the three infinitesimal factors to native one-parameter subgroups -/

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

open Cayley OneParam Filter ContinuousLinearMap
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv
variable (hd : ∀ x y, W.d x y = M.form x y)
  (hY : Stabilizers Y A.native.K.subtype a.inclusion)
  (hs : Module.finrank ℝ D' = Module.finrank ℝ D + 2 * Module.finrank ℝ Z)
  (hc : ∀ h, B₀ h = 1 → h ∈ Q.R)

def directions (m₀ : A.G →* U.G) (η : S₀ →* U.G) : Set (ℝ → U.G) :=
  {d | Direction d ∧ ((∃ p, Direction p ∧ d = U.native.K.subtype ∘ p) ∨
    (∃ p, Direction p ∧ d = m₀ ∘ p) ∨ (∃ p, d = η ∘ p))}

include a D₀ hd in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem compact_axis {L : D' →L[ℝ] D'} (h : L ∈ tangentK (W := W) M) :
    ∃ d ∈ directions (A := A) (U := U) m₀ η, ∀ t, B₀ (d t) = NormedSpace.exp (t • L) := by
  obtain ⟨ht,hk,_,he⟩ := a.compact_data M D₀ hd
  obtain ⟨d,hd',he'⟩ := direction (B₀.comp U.native.K.subtype) (tangentK (W := W) M)
    ht.isClosedMap hk he ⟨L,h⟩
  exact ⟨U.native.K.subtype ∘ d,⟨Direction.map _ continuous_subtypeVal hd',
    Or.inl ⟨d,hd',rfl⟩⟩,he'⟩

include a D₀ hd hY in
omit [FiniteDimensional ℝ Z] in
theorem middle_axis {N : D →L[ℝ] D} (h : N ∈ lie (W.middleForm M) W.a) :
    ∃ d ∈ directions (A := A) (U := U) m₀ η, ∀ t,
      B₀ (d t) = NormedSpace.exp (t • liftMiddle Y N) := by
  have hj' := a.middle M hd
  have hk := C.finite (F.phase k).source
  have hA := proper_matrix A₀ C.cont
    (closed_middle Y hY (W.closed_right M hj' hd D₀ a.image)) hk.isCompact
  have he (X) (hX : X ∈ lie (W.middleForm M) W.a) (t : ℝ) :
      NormedSpace.exp (t • X) ∈ Set.range A₀ := by
    have he := exp_preserves _ _ X hX t
    let L := NormedSpace.exp (t • X)
    let e := LinearEquiv.ofBijective L.toLinearMap (exp_bijective (t • X))
    have ha : C.Forms W.u W.a := by
      obtain ⟨i,hi,_⟩ := a.imag
      obtain ⟨j,hj,_⟩ := a.real
      exact ⟨a.source,⟨i,hi⟩,j,hj⟩
    obtain ⟨g,hg⟩ := C.full ha e he.2 (fun x y ↦ by
      rw [← form_eq M hd,← form_eq M hd]
      exact he.1 x y)
    exact ⟨g,ContinuousLinearMap.ext hg⟩
  obtain ⟨d,hd',he'⟩ := direction A₀ _ hA.isClosedMap hk he ⟨N,h⟩
  obtain ⟨_,hm,_⟩ := a.continuous M hj' D₀ hd hY
  exact ⟨m₀ ∘ d,⟨Direction.map _ hm hd',Or.inr (Or.inl ⟨d,hd',rfl⟩)⟩,exp_middle Y he'⟩

end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
