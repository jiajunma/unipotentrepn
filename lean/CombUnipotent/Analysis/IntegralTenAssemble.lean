import CombUnipotent.Analysis.SymplecticTested
import CombUnipotent.Analysis.SymplecticGrowthSum
import CombUnipotent.Analysis.IntegralTenD

/-! # Assembling all tested real forms with one common target height -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u

variable {K L G D : Type*} [Group K] [Group L] [Group G] [Group D]
  [TopologicalSpace K] [TopologicalSpace D] [MeasurableSpace K] [MeasurableSpace G]
  {dk : Measure K} {dg : Measure G}
  {i : K →* L} {j : G →* L} {ι : D →* L}
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {F : Type*} [AddCommGroup F] [Module ℂ F] {α : G → Pairing E F}
  {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
  {U : Cases s xs → Type}
  [∀ k, AddCommGroup (U k)] [∀ k, Module ℂ (U k)] [∀ k, TopologicalSpace (U k)]
  {σ : ∀ k, L → U k →L[ℂ] U k} {a b : Signs × Bool → Three} {A : WeakAC.{u} D}

open Symplectic.RadialGrowth

/-- Each χ is either the trivial character or a determinant sign. The
height is intrinsic to the common target, independent of the intermediate form. -/
theorem Tests.assemble {n : ℕ} (t : D → Coord n)
    (χ : Cases s xs → D → ℂ)
    (hχ : ∀ k y, ‖χ k y‖ = 1)
    (h : ∀ k : Cases s xs, ∃ T : Tested dg dk i j ι A α (σ k) (a k.val) (b k.val)
      (formula s xs q k.val.1 (source v k.val.2)) (secondMap s xs q k.val.1 (a k.val).integral),
      (∀ y, ‖χ k y‖ = 1) → Moderate (weight t) T.out) :
    ∃ T : Tests dg dk i j ι A α σ q v a b, Moderate (weight t) (piAct fun k ↦ (T k).out) := by
  choose T hT using h
  exact ⟨T,Symplectic.RadialGrowth.sum (weight_one t) (fun k ↦ hT k (hχ k))⟩

end BMSZ.Analysis.SectionTen
