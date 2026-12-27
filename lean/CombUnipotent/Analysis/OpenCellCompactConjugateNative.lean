import CombUnipotent.Analysis.OpenCellCompactConjugateCoordinates

/-! # The native compact chart and both adjoint coordinates -/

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

def tangentK := lie (W.smallForm M) W.b ⊓ lie (innerₗ D') W.b

variable (hd : ∀ x y, W.d x y = M.form x y)

include a hd D₀ in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem compact_data :
    IsProperMap (B₀.comp U.native.K.subtype) ∧
      {g : U.native.K | B₀ g = 1}.Finite ∧
      (∀ᶠ g : U.native.K in 𝓝 1, read (B₀ g) ∈ tangentK (W := W) M) ∧
      ∀ X ∈ tangentK (W := W) M, ∀ t : ℝ,
        NormedSpace.exp (t • X) ∈ Set.range (B₀.comp U.native.K.subtype) := by
  have := U.dk_compact
  let S := B₀.comp U.native.K.subtype
  have hs : IsProperMap S := (C'.cont.comp continuous_subtypeVal).isProperMap
  refine ⟨hs,(C'.finite (F.phase k).target).preimage Subtype.val_injective.injOn,?_,?_⟩
  · have ht : Tendsto S (𝓝 1) (𝓝 1) := by simpa using hs.continuous.tendsto 1
    filter_upwards [ht.eventually near_read] with g hg
    exact ⟨group_back _ _ _ (W.small_preserves M hd D₀ g) hg.1,
      group_back _ _ _ ⟨(C'.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) a.metric₂ g).mp g.prop,
        (W.small_preserves M hd D₀ g).2⟩ hg.1⟩
  · intro X hX t
    have h := exp_preserves _ _ X hX.1 t
    have h' := exp_preserves _ _ X hX.2 t
    let L := NormedSpace.exp (t • X)
    let e := LinearEquiv.ofBijective L.toLinearMap (exp_bijective (t • X))
    obtain ⟨g,hg⟩ := C'.full a.right e h.2 (fun x y ↦ by
      rw [← W.small_apply M hd,← W.small_apply M hd]
      exact h.1 x y)
    have hm : g ∈ U.native.K := by
      apply (C'.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) a.metric₂ g).mpr
      intro x y
      rw [hg,hg]
      exact h'.1 x y
    exact ⟨⟨g,hm⟩,ContinuousLinearMap.ext hg⟩

include a hd D₀ in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem compact_coordinates :
    Derivative.Coordinates (MonoidHom.id U.native.K) {d | Direction d} {d | Direction d} := by
  obtain ⟨hc,hk,hr,he⟩ := a.compact_data M D₀ hd
  obtain ⟨u,hu,⟨S⟩⟩ := full_chart (B₀.comp U.native.K.subtype) (tangentK (W := W) M) hk he hc hr
  have := FiniteDimensional.completeSpace ℝ ↥(tangentK (W := W) M)
  exact MatrixAdjoint.coordinates hc.continuous continuous_id hu S (fun _ h ↦ h) (fun _ h ↦ h)

end SplitCoordinates
end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
