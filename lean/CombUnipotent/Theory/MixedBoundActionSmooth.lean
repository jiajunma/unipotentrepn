import CombUnipotent.Theory.MixedBoundActionIdeal

/-! # The closed-kernel argument on the given smooth Fréchet space -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (P : Central.Parameters D S) (A : P.Action)


variable (X : Smooth S)

include A in
theorem smooth [IsNoetherianRing S.R]
    (hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _))
    (hi : Analysis.Positive.Irreducible (fun g ↦ (X.π g).toLinearMap))
    (hz : Infinitesimal X.d S.center.incl (S.center.character S.rows))
    {n : ℕ} (hu : Growth (Annihilator.ideal X.d) n) (hl : ∀ d < n, ¬ Growth P.left d) :
    P.ideal ≤ Annihilator.ideal X.d := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  have := Analysis.OpenCell.frechet_baire X.E
  exact annihilates P A X.compat hi hz hu hl

omit [LocalAssumptions D] in
theorem dense (hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _)) :
    algebraicAnn S.native.K.subtype X.π X.d = (Annihilator.ideal X.d : Set S.R) := by
  have : CompactSpace S.native.K := S.native.compact
  have : SecondCountableTopology S.native.K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hs : ∀ x, Continuous fun k : S.native.K ↦ X.π (S.native.K.subtype k)⁻¹ x :=
    fun x ↦ (X.strong x).comp continuous_subtypeVal.inv
  rw [Annihilator.coe]
  exact X.compat.derived.smooth (dk := (MeasureTheory.Measure.haar (G := S.native.K)).inv)
    hc hs S.native.separates

include A in
theorem good [IsNoetherianRing S.R]
    (ho : DualPart.OrbitInput S.rows (Counting.root S.sig.kind)) (he : S.ideal = P.left)
    (hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _))
    (ht : Nontrivial X.E)
    (hi : Analysis.Positive.Irreducible (fun g ↦ (X.π g).toLinearMap))
    (hz : Infinitesimal X.d S.center.incl (S.center.character S.rows))
    {n : ℕ} (hu : Growth (Annihilator.ideal X.d) n) (hl : ∀ d < n, ¬ Growth P.left d) :
    algebraicAnn S.native.K.subtype X.π X.d = S.ideal := by
  have ha := smooth P A X hc hi hz hu hl
  rw [GoodParameter.singular P ho] at ha
  rw [dense X hc,he,(Annihilator.maximal P.left_max).mp ha]

end BMSZ.Theory.MixedBound
