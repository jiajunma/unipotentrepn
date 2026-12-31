import CombUnipotent.Theory.MixedIntegralPairFubini

/-! # One positive finite sample on the product of compact groups -/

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

open MeasureTheory MixedIntegral
open scoped InnerProductSpace
namespace MixedParameter.Direct

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F} {p : Flag b k}
  (H : Direct b r f k d p) (v : b.Realized r)

variable (x : Paints k) {Y : Action (M.G k.s k.z)}
  (e : Action.Match Y (H.target v x))
  (D₀ : MixedIntegral.Metric (LeviAction (p := p) v x.2))

set_option maxHeartbeats 1000000 in
theorem paired_gram {J : Type} [Fintype J] (z : J → Y.V) :
    let K := Flag.compactGroup (position b r f k)
    let U := Segment.K L.quaternionic L.rows
    let μ := (Measure.haar (G := K)).prod (Measure.haar (G := U))
    ∃ n : ℕ, n ≤ Module.finrank ℝ (J × J → ℂ) + 1 ∧
      ∃ (w : Fin n → ℝ) (g : Fin n → K × U),
        (∀ i, 0 < w i) ∧ ∑ i, w i = μ.real Set.univ ∧
        ∀ j l, ∑ i, w i • H.pairedCoefficient v x e D₀ (z j) (z l) (g i) =
          ∫ a, H.integrand v x e D₀ (z j) (z l) a ∂Measure.haar := by
  intro K U μ
  let : SecondCountableTopology U := Topology.IsInducing.subtypeVal.secondCountableTopology
  let α := fun a (j : J × J) ↦ H.pairedCoefficient v x e D₀ (z j.1) (z j.2) a
  have hc : Continuous α := continuous_pi fun _ ↦ H.continuous_paired v x e D₀ _ _
  obtain ⟨n,hn,w,g,hw,hs,ht⟩ := Quadrature.simultaneous μ α hc
  exact ⟨n,hn,w,g,hw,hs,fun j l ↦ (ht (j,l)).trans (H.double_pair v x e D₀ _ _).symm⟩

end MixedParameter.Direct
end BMSZ.Theory
