import CombUnipotent.Theory.MixedIntegralPairGram

/-! # The two compact integrations for the same invariant metric -/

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

variable (Q : MixedIntegral.Metric Y)

/-- The scalar compact integration and the outer compact integration
are both evaluated on the given section. The Gram samples live on
their product, and the weights keep the prescribed total mass. -/
def CompactIntegrals : Prop :=
  let K := Flag.compactGroup (position b r f k)
  let U := Segment.K L.quaternionic L.rows
  let μ := (Measure.haar (G := K)).prod (Measure.haar (G := U))
  (∀ z t : Y.V,
    let a := H.pairedCoefficient v x e D₀ z t
    Integrable a μ ∧
    (∀ j, Integrable (fun g ↦ a (g,j)) Measure.haar) ∧
    (∀ g, Integrable (fun j ↦ a (g,j)) Measure.haar) ∧
    Q.form.B z t = (∫ u, a u ∂μ) ∧
    Q.form.B z t = (∫ g, ∫ j, a (g,j) ∂Measure.haar ∂Measure.haar) ∧
    Q.form.B z t = ∫ j, ∫ g, a (g,j) ∂Measure.haar ∂Measure.haar) ∧
  ∀ (J : Type) [Fintype J] (z : J → Y.V),
    ∃ n : ℕ, n ≤ Module.finrank ℝ (J × J → ℂ) + 1 ∧
      ∃ (w : Fin n → ℝ) (g : Fin n → K × U),
        (∀ i, 0 < w i) ∧ ∑ i, w i = μ.real Set.univ ∧
        ∀ j l, Q.form.B (z j) (z l) =
          ∑ i, w i • H.pairedCoefficient v x e D₀ (z j) (z l) (g i)

set_option maxHeartbeats 900000 in
theorem compact_integrals (hq : ∀ z t, Q.form.B z t =
    ∫ g, H.integrand v x e D₀ z t g ∂Measure.haar) :
    H.CompactIntegrals v x e D₀ Q := by
  constructor
  · intro z t
    have hi := H.integrable_pair v x e D₀ z t
    have hp := (hq z t).trans (H.double_pair v x e D₀ z t)
    refine ⟨hi,H.each_pair v x e D₀ z t,?_,hp,hp.trans (integral_prod _ hi),
      (hq z t).trans (H.reverse_pair v x e D₀ z t)⟩
    exact fun g ↦ ((H.continuous_paired v x e D₀ z t).comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  intro J _ z
  obtain ⟨n,hn,w,g,hw,hs,ht⟩ := H.paired_gram v x e D₀ z
  exact ⟨n,hn,w,g,hw,hs,fun j l ↦ (hq _ _).trans (ht j l).symm⟩

end MixedParameter.Direct
end BMSZ.Theory
