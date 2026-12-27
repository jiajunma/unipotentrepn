import CombUnipotent.Theory.SectionFull

/-! # The compact realization of normalized smooth induction -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory
open Analysis.OpenCell.Compact.Extension (order)

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
    [TopologicalSpace G] {Z : Set (ℝ → G)}
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {A : Decomposition Q dk} {X : Action H} {Y : Action G}
    {S : Sections A X Y} {D : Set (ℝ → K)}

/-- Normalized induction in the smooth compact picture. The directions
belong to the compact group. In this realization one checks covariance
on the full group and smoothness on the compact restriction. -/
structure CompactSections (S : Sections A X Y) (D : Set (ℝ → K)) : Prop where
  complete : CompleteModel Y
  smooth : ∀ y, Smooth D (fun k : K ↦ S.realize y k)
  onto : ∀ f : G → X.V, Covariant S f → Smooth D (fun k : K ↦ f k) →
    ∃ y, ∀ a, S.realize y a = f a

namespace CompactSections
variable {V : Action M}

/-- The lift is continuous by the closed graph theorem, applied to
the point evaluations of the section. -/
theorem lift (m : CompactSections S D) (c : CompleteModel V) (L : G → V.V →L[ℂ] X.V)
    (sm : ∀ v, Smooth D (fun k : K ↦ L k v)) (co : ∀ v, Covariant S (fun a ↦ L a v)) :
    ∃ T : V.V →L[ℂ] Y.V, ∀ v a, S.realize (T v) a = L a v :=
  Full.linear m.complete c L (fun v ↦ m.onto _ (co v) (sm v))

end CompactSections
end SmoothInduction

end BMSZ.Theory
