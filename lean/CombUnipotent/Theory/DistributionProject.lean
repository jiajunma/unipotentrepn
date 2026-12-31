import CombUnipotent.Theory.DistributionTransport

/-! # Projection on disjoint blocks in a conjugate pair of representations -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Langlands (pull)
open UnitaryLift (ShortExact)

namespace CharacterSpace
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {G H : Type} [Group G] [Group H]
    {X : CharacterSpace G} {I : Type}
variable (hx : X ∈ D.characters G) (hc : X.ClosedUnderSubobjects)

namespace Block
variable (b : X.Block I)

theorem fixed (w : I →₀ ℂ) : projector b hx hc (b.expand w) = b.expand w := by
  simp only [expand,Finsupp.linearCombination_apply,Finsupp.sum,Function.comp_apply,
    map_sum,map_smul,projector_fixed]

/-- The conjugate of a block has no irreducible in common with it. -/
def DisjointPull (b : X.Block I) (f : G →* G) : Prop :=
  ∀ i j, ¬ Nonempty (Action.Match (b.π i) (pull f (b.π j)))

variable (f : G →* G) (onto : Function.Surjective f)
    (stable : ∀ U ∈ X.cw, pull f U ∈ X.cw) (dis : b.DisjointPull f)

include onto stable dis

theorem kill (w : I →₀ ℂ) :
    projector b hx hc (transport f hx hc (b.expand w)) = 0 := by
  simp only [expand,Finsupp.linearCombination_apply,Finsupp.sum,Function.comp_apply,
    map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro i _
  rw [transport_simple hx hc f stable (b.member i) (b.simple i),
    projector_zero hx hc b (stable _ (b.member i)) (simplePull f onto (b.simple i))
      (fun j ↦ dis j i),smul_zero]

/-- A trace expansion can be used when the indicated quotient has finite length. -/
theorem select {V W : Action G} (len : GoodCoinvariant.Length X.category W)
    (v : V ∈ X.cw) (h : W ∈ X.cw)
    (u : ShortExact (pull f W) V W)
    {w : I →₀ ℂ} (e : X.trace W = b.expand w) :
    projector b hx hc (X.trace V) = X.trace W := by
  rw [(hCharacterAdditive.out X hx).2 _ (stable _ h) _ v _ h u,
    ← transport_finite hx hc f stable h len,e,map_add,
    b.kill hx hc f onto stable dis,b.fixed hx hc,zero_add]

end Block
end CharacterSpace

end BMSZ.Theory
