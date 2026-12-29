import CombUnipotent.Analysis.NativeRallisBlockVertical

/-! # The compact frame and the expansion of target operators -/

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
variable {s : Kind}
  {S₀ : Type*} [Group S₀] {η : S₀ →* U.G} {m₀ : A.G →* U.G}
  {Z I V : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup V] [Module ℂ V]
  {Q : Gram.Parabolic m₀ η U.native.K.subtype} {Y : Gram.Witt Q A₀ B₀ Z}
  (W : Diagonal.Forms Y T I) (M : Hyperbolic.Space W.b)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y) (E : (W.planeDatum M hj).Paper V)
  {P : Subgroup R.G}
namespace BlockRow
variable (F : BlockRow A U R s)
  (D₀ : Diagonal Y P T F.j F.ι)

namespace SplitCoordinates
variable {C C' C₀ W F} (a : F.SplitCoordinates C C' C₀ W)

open Cayley OneParam Filter ContinuousLinearMap
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv
variable (hd : ∀ x y, W.d x y = M.form x y)
  (hY : Stabilizers Y A.native.K.subtype a.inclusion)
  (hs : Module.finrank ℝ D' = Module.finrank ℝ D + 2 * Module.finrank ℝ Z)
  (hc : ∀ h, B₀ h = 1 → h ∈ Q.R)

include a D₀ hd hY hc hs in
theorem frame :
    Frame m₀ η U.native.K.subtype {p | Direction p}
      (directions (A := A) (U := U) m₀ η) {p | Direction p} := by
  refine ⟨fun p h ↦ Direction.zero h,?_,a.compact_coordinates M D₀ hd,?_⟩
  · refine MatrixAdjoint.coordinates_of_realized (lie (W.smallForm M) W.b)
      C'.cont continuous_subtypeVal (fun _ h ↦ h) (fun _ h ↦ h.1)
      (C'.finite F.phase.target) ?_ (a.tangent_axes M D₀ hd hY hs hc)
    have ht : Tendsto B₀ (𝓝 1) (𝓝 1) := by simpa using C'.cont.tendsto 1
    filter_upwards [ht.eventually near_read] with g hg
    exact group_back _ _ _ (W.small_preserves M hd D₀ g) hg.1
  · rintro d ⟨_,h|⟨p,hp,he⟩|h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨p,hp,hp,he⟩)
    · exact Or.inr (Or.inr h)

include a D₀ hd in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem chart : Chart U.dk {d | Direction d} := by
  obtain ⟨ht,hk,hr,he⟩ := a.compact_data M D₀ hd
  exact MatrixBox.chart U.dk (tangentK (W := W) M) (B₀.comp U.native.K.subtype)
    ht hk hr he

open Derivative Closure
variable {Z' : Type*} [AddCommGroup Z'] [Module ℂ Z'] [UniformSpace Z']
  [IsUniformAddGroup Z'] [PolynormableSpace ℂ Z'] [T2Space Z'] [FirstCountableTopology Z']
  [CompleteSpace Z'] {ρ : U.G →* (Z' →L[ℂ] Z')}

include a D₀ hd hY hc hs in
theorem operators (hρ : Regular U.native.K.subtype {d | Direction d} ρ)
    {n : ℕ} {L : Z' →L[ℂ] Z'} (h : Order (generators ρ {d | Direction d}) n L) :
    Order (generators ρ (directions (A := A) (U := U) m₀ η)) n L := by
  refine MatrixAdjoint.expand (lie (W.smallForm M) W.b) C'.cont (C'.finite F.phase.target)
    ?_ (a.tangent_axes M D₀ hd hY hs hc) ?_ h
  · have ht : Tendsto B₀ (𝓝 1) (𝓝 1) := by simpa using C'.cont.tendsto 1
    filter_upwards [ht.eventually near_read] with g hg
    exact group_back _ _ _ (W.small_preserves M hd D₀ g) hg.1
  · exact fun p hp x b ↦ (hρ.smooth p hp.1 x b).of_le (by simp)

end SplitCoordinates
end BlockRow

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
