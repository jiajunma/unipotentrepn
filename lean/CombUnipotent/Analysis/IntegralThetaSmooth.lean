import CombUnipotent.Analysis.IntegralThetaAlgebraic
import CombUnipotent.Analysis.SymplecticCycles

/-! # Cycle comparisons for successive smooth quotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module MeasureTheory QuotientDual _root_.ILS
open scoped Classical

universe u
variable {C : Type*} [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {D K I V : Type*} [Group K] [Group D] [Fintype I] [AddCommGroup V] [Module ℂ V]
  {X Y : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {i : K →* D} {t : D → X →L[ℂ] X} {r : D → Y →L[ℂ] Y}
  {P : Paths V D I} {F : Layers V X}
  [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  [dk.IsOpenPosMeasure] [dk.IsInvInvariant] [SeparatingDual ℂ X] [SeparatingDual ℂ Y]
  {Z : Associated.{u} (Poly V) K C} {v : C →+ MarkedCycle}

theorem Associated.quotient_marked (h : Layers.Good P i t F) (ht : Z.valid h.compact)
    (hv : Monotone v) (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (q : X →L[ℂ] Y) (hq : Function.Surjective q)
    (he : ∀ g x, q (t g x) = r g (q x)) {y : MarkedCycle}
    (hy : ∀ T : Layers V Y, ∀ hT : Layers.Good P i r T, Z.valid hT.compact →
      v (Z.value hT.compact) = y) :
    0 ≤ y ∧ ∃ k : MarkedCycle, 0 ≤ k ∧ v (Z.value h.compact) = y + k := by
  obtain ⟨T,hT,p,hp,he'⟩ := h.equivariant_image hs ha q hq he
  obtain ⟨ht',hl⟩ := Associated.of_surjection ht p hp he'
  rw [← hy T hT ht']
  refine ⟨?_,v (Z.value h.compact) - v (Z.value hT.compact),sub_nonneg.mpr (hv hl),?_⟩
  · simpa using hv (Z.positive ht')
  · abel

end BMSZ.Analysis.SectionTen.Moment
