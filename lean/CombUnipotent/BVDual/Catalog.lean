import CombUnipotent.BVDual.Charts
import CombUnipotent.Theory.GoodOscillatorChartDuflo

/-! # The actual chosen ideal on the good-parity stages -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module MixedBound GoodOscillator
open scoped Classical

open GoodCoinvariant GoodTower GoodParameter

variable {D : LocalData} [hBarbaschVogan : Fact (LocalData.BarbaschVoganOn D)]
  [hMetaplecticDuality : Fact (LocalData.MetaplecticDualityOn D)] {M : Models}
  {b : Catalog D M} (i : Parameter) (g : AtGroup (b.realForm i))
  (A : (b.realForm i).F.Action (b.stage i).space.isometryGroup)

variable (hr : datum (b.point i (E := D)) (goodLie i g) A ∈
      D.dualityModels (b.stage i))

omit hBarbaschVogan hMetaplecticDuality in
theorem chosen_core (b : Catalog D M) (i : Parameter) :
    (b.stage i).ideal = (b.point i (E := D)).ideal := by
  rw [stable_ideal _ (b.input i)]
  exact b.chosen _ (E := D)

include hr

/-- The result uses the very ideal that defines the good stage,
with the original row list and kind of the parameter. -/
theorem catalog_formula :
    ∃ I : TwoSidedIdeal (b.stage i).R,
      (b.stage i).ideal = I ∧ Maximal (A.Admissible (b.character i)) I ∧
      variety (goodLie i g) I =
        shapeClosure (b.stage i).space (bvCols i.xs (root i.s)) := by
  let P := b.point i (E := D)
  refine ⟨P.ideal,chosen_core b i,(A.maximal_iff g.duflo P.χ _).mpr rfl,?_⟩
  have h := lemma_4_6 P (b.input i) (goodLie i g) A hr
  rw [b.kind i] at h
  exact h

theorem catalog_lower :
    ContainsDual (goodLie i g) (goodFrame b i) (b.point i (E := D)) :=
  registered_lower _ (b.input i) _ _ A hr

theorem catalog_bounded (hd : OrbitBounds (b.stage i))
    (hs : CompactSaturation (goodLie i g) (goodFrame b i)) :
    OrbitFrame.BoundedBK (b.stage i) :=
  good_of_orbits i g hd (catalog_lower i g A hr) hs

end BMSZ.Theory.BVDual
