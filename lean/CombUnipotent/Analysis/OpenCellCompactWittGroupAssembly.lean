import CombUnipotent.Analysis.OpenCellCompactWittGroupCompact

/-! # Typed target parabolic, Witt data and faithful radical -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Induction
namespace WittParabolic
variable {H U D Z I : Type*} [Group H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {B : H →* (D →L[ℝ] D)}
namespace Coordinates
variable (W : Coordinates B U Z I)
variable {G : Type*} [Group G] {m : G →* H} {A : G →* (U →L[ℝ] U)}
open ContinuousLinearMap
variable {W} (M : W.Middle A m)

variable {K : Type*} [Group K] {i : K →* H}

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  (h : Function.Injective B ∨ (IsClosedMap B ∧ IsPreconnected (Set.range A)))
  (hi : W.CompactImage i)
  {S : Type*} [Group S] {η : S →* H}
  (hη : ∀ g, (∃ s, g = η s) ↔ g ∈ W.small)


omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] in
include M in
theorem Middle.in_flag (g) : m g ∈ W.flag :=
  (show W.Stable (m g) from fun z ↦ ⟨z,M.split g _ (W.orth z)⟩)

def parabolic (M : W.Middle A m)
    (h : Function.Injective B ∨ (IsClosedMap B ∧ IsPreconnected (Set.range A)))
    (hi : W.CompactImage i) (hη : ∀ g, (∃ s, g = η s) ↔ g ∈ W.small) :
    Gram.Parabolic m η i where
  P := W.flag
  R := W.levi
  N := W.radicalGroup
  compact := W.decompose hi
  levi _ hg := M.factor hg
  subgroup g := (hη g).trans (W.small_factor g)
  commute := M.commute h
  radical g _ hn := W.radical_normal (M.in_flag g) hn

def witt (M : W.Middle A m)
    (h : Function.Injective B ∨ (IsClosedMap B ∧ IsPreconnected (Set.range A)))
    (hi : W.CompactImage i) (hη : ∀ g, (∃ s, g = η s) ↔ g ∈ W.small) :
    Gram.Witt (parabolic M h hi hη) A B Z where
  j := W.j
  l := W.l
  orth := W.orth
  J := W.J
  form g x y := by
    rw [← W.pair_middle,← W.pair_middle,← M.action,← M.action,W.preserve]
  middle := M.action
  split := M.split
  small _ hr := hr.2.1
  stable _ hr := hr.1
  trivial _ hn := W.shift (W.radical_le hn)
  radical _ hn := W.fixed (W.radical_le hn)
  compact := W.compact_norm hi

theorem faithful :
    Diagonal.Forms.FaithfulRadical (parabolic M h hi hη) B where
  normal _ hr _ hn := W.radical_normal hr.1 hn
  faithful := W.radical_faithful

omit [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] in
theorem subtype (W : Coordinates B U Z I) (g) :
    (∃ s, g = W.small.subtype s) ↔ g ∈ W.small :=
  ⟨by rintro ⟨s,rfl⟩; exact s.prop,fun hg ↦ ⟨⟨g,hg⟩,rfl⟩⟩

end Coordinates
end WittParabolic

end Compact
end BMSZ.Analysis.OpenCell
