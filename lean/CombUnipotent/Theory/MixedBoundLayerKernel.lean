import CombUnipotent.Theory.MixedBoundLayerQuotient

/-! # No invisible closed kernel in the integral comparison -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open Analysis.StarExact MeasureTheory
open _root_.ILS Orbit.MYD

variable {S : Stage} (X : Smooth S) (M N : Invariant X.π)


variable {D : LocalData} [LocalAssumptions D] (u : OrbitFrame S)
  (P : Central.Parameters D S)
  (d : S.toClassicalGroup.CoverData)
  (ho : DualOrbit S.rows (root S.sig.kind))
  (e : Estimates u P)
  (hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _))
  (hg : Genuine S.native.defining X.π)
  (hz : Infinitesimal X.d S.center.incl (S.center.character S.rows))
  (hf : ACC X.π)

include u P d ho e hc hg hz hf

theorem no_invisible (hm : (assignment d u.orbit).has
    (restricted X.π M.val M.prop.2) 0) : M.val = ⊥ := by
  by_contra hn
  have ht : zeroSub X.π < M := show (⊥ : Submodule ℂ X.E) < M.val from bot_lt_iff_ne_bot.mpr hn
  obtain ⟨L,_,hl⟩ := maximal_in hf ht
  obtain ⟨c,hc',hs⟩ := InductionStep.Associated.layer L hm
  have hn' := nonzero u P (quotient X M L) d ho e (quotient_complete X M L hc)
    (layer_nonzero M L hl.1) (InductionStep.simple M L hl)
    (hz.subquotient X.compat.derived.stable M L) (quotient_genuine X M L hg) hc'
  exact hn' (hs.antisymm ((assignment d u.orbit).effective hc'))

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]
  {ρ : S.G →* (Y →L[ℂ] Y)} {v : MarkedCycle} {q : X.E →L[ℂ] Y}

theorem kernel_injective (ht : (assignment d u.orbit).has X.π v)
    (hr : (assignment d u.orbit).has ρ v) (hw : IsOpenMap q)
    (hq : Function.Surjective q) (he : ∀ g x, q (X.π g x) = ρ g (q x)) :
    Function.Injective q :=
  LinearMap.ker_eq_bot.mp (no_invisible X (InductionStep.kernel he) u P d ho e hc hg hz hf
    (InductionStep.Associated.kernel_null ht hr hw hq he))


omit hf in
theorem identify (ht : (assignment d u.orbit).has X.π v)
    (hr : (assignment d u.orbit).has ρ v) (hw : IsOpenMap q)
    (hq : Function.Surjective q) (he : ∀ g x, q (X.π g x) = ρ g (q x)) :
    ∃ l : X.E ≃L[ℂ] Y, (∀ x, l x = q x) ∧ ∀ g x, l (X.π g x) = ρ g (l x) := by
  have : CompactSpace S.native.K := S.native.compact
  have : SecondCountableTopology S.native.K := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hs : ∀ x, Continuous fun k : S.native.K ↦ X.π (S.native.K.subtype k)⁻¹ x :=
    fun x ↦ (X.strong x).comp continuous_subtypeVal.inv
  obtain ⟨F,f,_⟩ := FamilyBounds.ranks d ht
  have ha := InductionStep.noetherian (dk := (Measure.haar (G := S.native.K)).inv)
    f hs S.native.separates hc
  have hi := kernel_injective X u P d ho e hc hg hz ha ht hr hw hq he
  let l := LinearEquiv.ofBijective q.toLinearMap ⟨hi,hq⟩
  have hl : Continuous l.symm := (hw.isQuotientMap q.continuous hq).continuous_iff.mpr (by
    change Continuous (l.symm ∘ l)
    simp only [Function.comp_def,l.symm_apply_apply]
    exact continuous_id)
  exact ⟨⟨l,q.continuous,hl⟩,fun _ ↦ rfl,he⟩

end BMSZ.Theory.MixedBound
