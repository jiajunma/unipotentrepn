import CombUnipotent.Theory.MixedBoundGeometryMaximal
import CombUnipotent.Analysis.IntegralCycleFamilyParabolicSupport

/-! # The open orbit and the stable annihilator from a bounded cycle -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module

variable {S : Stage} (u : OrbitFrame S)


variable {D : LocalData} [LocalAssumptions D] (P : Central.Parameters D S)
  (A : P.Action) (X : Smooth S)
  (d : S.toClassicalGroup.CoverData)
  (ho : DualOrbit S.rows (root S.sig.kind))
  (e : Estimates u P)
  (hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _))
  (ht : Nontrivial X.E)
  (hi : Analysis.Positive.Irreducible (fun g ↦ (X.π g).toLinearMap))
  (hz : Infinitesimal X.d S.center.incl (S.center.character S.rows))
  (hg : Genuine S.native.defining X.π)
  (hv : ∃ v, (assignment d u.orbit).has X.π v)

include d ho e hc ht hi hz hg hv

theorem consequences (F : Layers S.V X.E)
    (f : Layers.Good u.P S.native.K.subtype X.π F) :
    (∃ x ∈ Weak.matrices (A := S.toClassicalGroup) F, x ∈ S.space.p ∧ HasColumns x u.orbit) ∧
    (∃ n : ℕ, Growth (Annihilator.ideal X.d) n ∧ dimension S u.orbit = 2 * (n:ℤ) ∧
      ∀ l < n, ¬ Growth P.left l) := by
  obtain ⟨x,hx,n,gn,hn⟩ := e.upper X hc hg ht hi hz F f
  obtain ⟨v,hv⟩ := hv
  have h := Weak.bounded_source d hv f x hx
  have hp := Weak.supported_in_p (d := d) f hx
  obtain ⟨hx',he,hl⟩ := open_point u P X ho ht hz e.lower hp.1 h gn hn
  exact ⟨⟨x,hx,hp,hx'⟩,n,gn,he,hl⟩

include A in
theorem bounded : P.ideal ≤ Annihilator.ideal X.d := by
  have := e.noetherian
  obtain ⟨v,hm⟩ := hv
  obtain ⟨F,f,_⟩ := FamilyBounds.ranks d hm
  obtain ⟨n,gn,_,hl⟩ :=
    (consequences u P X d ho e hc ht hi hz hg ⟨v,hm⟩ F f).2
  exact smooth P A X hc hi hz gn hl

end BMSZ.Theory.MixedBound
