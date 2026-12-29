import CombUnipotent.Annihilator.CompactLayer
import CombUnipotent.Annihilator.AllCompactTests
import CombUnipotent.Howe.AlgebraicAverage
import CombUnipotent.Analysis.IntegralTenSchur

/-! # Admissibility descends to arbitrary joint subquotients
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical
open BMSZ.Analysis.SectionTen.HarishChandra hiding Factor
open MeasureTheory

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
  {X : HCModule S} {N : Fibre S.PairAlgebra} {U V : Submodule ℂ X.joint.V}
  (f : Factor X.joint N U V)

theorem layer_tests : FiniteTypes (layerCompact f) := by
  have : CompactSpace S.K.G := S.compact
  letI : MeasurableSpace S.K.G := borel _
  have : BorelSpace S.K.G := ⟨rfl⟩
  let dk := Measure.haar (G := S.K.G)
  have := BMSZ.Analysis.SectionTen.InductionStep.compact_right dk
  have := BMSZ.Analysis.Positive.ClassicalRoots.inversion dk
  obtain ⟨g, he⟩ := extend_factor f
  rw [← induced_compact f g he]
  intro E _ _ _ δ
  exact g.finite_tests (r := X.action) X.compact_continuous (fun x ↦ Module.Finite.of_fg (X.locallyFinite x))
    X.compact_tests (compact_respects f) dk δ

theorem layer_admissible (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (δ : Representation ℂ S.K.G E) :
    FiniteDimensional ℂ (δ.IntertwiningMap (layerCompact f)) :=
  intertwiners_of_compact_tests _ (layer_tests f) δ

end BMSZ.Counting.Continuation.AV.Composition
