import CombUnipotent.Howe.CompactSheets

/-!
# Unique rational extension across the compact cover

The construction applies at every rank and does not prescribe a
character of the covering kernel.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Regular PolynomialImage
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G K X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q} {ρ : K →* G}

open MeasureTheory HarishChandra

variable [FiniteDimensional ℂ V] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  (c : RealMatrix s ρ) (hs : ClassicalCover s) (hi : Function.Injective ρ)
  (ho : ∀ z : s.realCompact, ∃ k, ρ k = z.val)
  (r : K →* Module.End ℂ X)
  (hr : weakContinuous r) (hf : ∀ x, FiniteDimensional ℂ (orbit r x))

include dk c hs hi ho hr hf

theorem compact_extension :
    ∃! q : G →* Module.End ℂ X, Rational s q ∧ ∀ k, q (ρ k) = r k := by
  apply sheet_action r hs.sheets ho
  intro x
  obtain ⟨y,z,hx,hy,hz⟩ := deck_split r hs hi ho x
  obtain ⟨a,ha,ea⟩ := twisted_continues r dk c hr hf z hz
  obtain ⟨b,hb,eb⟩ := orbit_continues r dk c hr hf y hy
  refine ⟨fun g ↦ (s.vacuum g)⁻¹ • a g + b g,⟨a,b,ha,hb,fun g ↦ ?_⟩,fun k ↦ ?_⟩
  · rw [smul_add,smul_inv_smul₀ (s.vacuum_ne g)]
  change (s.vacuum (ρ k))⁻¹ • a (ρ k) + b (ρ k) = r k x
  rw [ea,eb,inv_smul_smul₀ (s.vacuum_ne _),add_comm,← map_add,hx]

end BMSZ.AC
