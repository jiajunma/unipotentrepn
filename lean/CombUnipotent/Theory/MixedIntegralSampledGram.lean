import CombUnipotent.Theory.MixedIntegralResult
import CombUnipotent.Theory.MixedIntegralSampling
import CombUnipotent.Theory.MixedIntegralReadout

/-! # A common compact sample for all pairings in a mixed representation -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

namespace GoodSiegel.Data

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r)

open MixedParameter MeasureTheory

variable {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F}
  {p : Flag (enlarged b) k} (H : Direct (enlarged b) r f k d p)
  (x : Paints k) {Y : Action (M.G k.s k.z)}

open MixedIntegral.ElementaryTensor

variable (e : Action.Match Y (H.target m.realized x))
  (W : m.ResidualIntegral x.2 p) (Q : MixedIntegral.Metric Y)

set_option maxHeartbeats 1400000 in
/-- The outer compact group and the inner plan are those of the given
normalized induction. Samples are values of its actual sections. -/
def SampledGram : Prop :=
  ∀ (J : Type) [Fintype J] (z : J → Y.V),
    let K := Flag.compactGroup (position (enlarged b) r f k)
    ∃ n : ℕ, n ≤ Module.finrank ℝ (J × J → ℂ) + 1 ∧
      ∃ (w : Fin n → ℝ) (g : Fin n → K),
        (∀ i, 0 < w i) ∧ ∑ i, w i = (Measure.haar (G := K)).real Set.univ ∧
        Readout W (H.linearMetric m.realized x) w
          (fun i j ↦ H.models.values (H.display m.realized x) (e.f (z j)) (g i))
          (fun j k ↦ Q.form.B (z j) (z k))

set_option maxHeartbeats 1800000 in
theorem sampled_gram (hq : ∀ z t, Q.form.B z t =
    ∫ g, H.integrand m.realized x e (m.residualMetric W) z t g ∂Measure.haar) :
    m.SampledGram H x e W Q := by
  intro J _ z
  obtain ⟨n,hn,w,g,hw,ht,hg⟩ := Flag.AtMatrix.gram H.models (H.display m.realized x)
    (H.linearMetric m.realized x) (m.residualMetric W) (fun j ↦ e.f (z j))
  refine ⟨n,hn,w,g,hw,ht,readout W _ w _ _ (fun j k ↦ ?_)⟩
  exact (hq (z j) (z k)).trans (hg j k).symm

end GoodSiegel.Data

end BMSZ.Theory
