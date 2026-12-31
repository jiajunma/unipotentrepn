import CombUnipotent.BVDual.Registered
import CombUnipotent.Theory.MixedBoundOrbitStage

/-! # The ideal of the Harish-Chandra chart and the compact support comparison -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module MixedBound GoodOscillator
open scoped Classical

variable {D : LocalData} [hBarbaschVogan : Fact (LocalData.BarbaschVoganOn D)]
  [hMetaplecticDuality : Fact (LocalData.MetaplecticDualityOn D)] {S : Stage}
  (P : Central.Parameters D S)
  (h : OrbitInput S.rows (root S.sig.kind))
  (u : OrbitFrame S) (v : Realization S.toClassicalGroup S.dirs)

variable (A : P.F.Action S.space.isometryGroup)

variable (hr : datum P v A ∈ D.dualityModels S)
open GoodCoinvariant GoodTower GoodParameter
include h

omit hBarbaschVogan hMetaplecticDuality in
/-- The chart may use a different group with the same action on
the two central extensions. Its ideal is the same stable core. -/
theorem on_chart {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {w : Position C S s z} {H : Type} [Group H] {B : P.F.Action H} (c : P.Chart B w) :
    S.ideal = P.ideal := by
  apply c.ordinary_ideal
  apply GoodParameter.no_exception
  rw [← w.kind]
  exact h

include hr

theorem chart_formula {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {w : Position C S s z} {H : Type} [Group H] {B : P.F.Action H} (c : P.Chart B w) :
    ∃ I : TwoSidedIdeal S.R, S.ideal = I ∧ Maximal (A.Admissible P.χ) I ∧
      variety v I = shapeClosure S.space (bvCols S.rows (root S.sig.kind)) :=
  ⟨P.ideal,on_chart P h c,(A.maximal_iff v.duflo P.χ _).mpr rfl,lemma_4_6 P h v A hr⟩

theorem registered_estimates (hd : OrbitBounds S) (hs : CompactSaturation v u) :
    Estimates u P :=
  from_compact v u P hd (registered_lower P h u v A hr) hs

end BMSZ.Theory.BVDual
