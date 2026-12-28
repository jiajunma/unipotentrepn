import CombUnipotent.Theory.SiegelScopeBounds

/-! # The full matrix group and its nonsplit metaplectic cover -/

noncomputable section

namespace BMSZ.Theory.SiegelScope
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual

open SiegelLength NativeMiddle
variable {R : ClassicalGroup} (c : R.CoverData)

include c

theorem linear (h : R.sig.kind ≠ .M) :
    Function.Bijective R.native.cover.proj ∧ Topology.IsEmbedding R.native.cover.proj := by
  exact ⟨⟨c.linear h,R.native.cover.onto⟩,(Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    R.native.cover.cont (c.linear h) R.native.cover.openMap).toIsEmbedding⟩

theorem compact (h : R.sig.kind = .M) :
    Topology.IsEmbedding (compactPair c) ∧
    ∀ (a : R.native.K) (z : ℂ), (R.native.cover.proj a.val,z) ∈ Set.range (compactPair c) ↔
      z ^ 2 = gradeDet R.native.defining a.val := by
  refine ⟨compactPair_embedding c h,fun a z ↦ ⟨?_,?_⟩⟩
  · rintro ⟨b,hb⟩
    have hp : R.native.cover.proj b.val = R.native.cover.proj a.val := congrArg Prod.fst hb
    have he : c.standard.line.value b.val = z := congrArg Prod.snd hb
    rw [← he,c.standard.line.square h _ b.prop]
    change LinearMap.det (OrthogonalSum.positive R.space (R.matrix.rep (R.native.cover.proj b.val))) =
      LinearMap.det (OrthogonalSum.positive R.space (R.matrix.rep (R.native.cover.proj a.val)))
    rw [hp]
  intro he
  have hz : z ≠ 0 := by
    rw [← c.standard.line.square h _ a.prop] at he
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at he
    exact (pow_ne_zero 2 (c.standard.line.ne a.prop)) he.symm
  exact compactPair_image c h a z hz he

theorem obstruction (h : R.sig.kind = .M) (hn : 0 < R.sig.p) :
    ∃ k : R.space.realGroup, k.val ∈ R.space.compactGroup ∧ k*k = 1 ∧
      ∀ g : R.G, rep R g = k → g*g ≠ 1 := by
  have hd : R.space.d = -1 := c.standard.line.phase (.inr (.inl h))
  obtain ⟨k,hk,he,hm⟩ := Fock.deck_involution R.space hd (by
    rw [R.native.matched.signature]
    exact hn)
  refine ⟨k,hk,he,fun g hg hsq ↦ ?_⟩
  have ha : g ∈ R.native.K := by
    change (rep R g).val ∈ R.space.compactGroup
    rwa [hg]
  have hb : gradeDet R.native.defining g = -1 := by
    change LinearMap.det (OrthogonalSum.positive R.space (rep R g)) = -1
    rwa [hg]
  have hc := c.standard.line.square h _ ha
  rw [hb,sq,← c.standard.line.mul _ ha _ ha,hsq,c.standard.line.one] at hc
  norm_num at hc

theorem nonsplit (h : R.sig.kind = .M) (hn : 0 < R.sig.p) (s : R.space.realGroup →* R.G) :
    ¬ Function.RightInverse s (rep R) := by
  intro hs
  obtain ⟨k,_,he,hm⟩ := obstruction c h hn
  exact hm _ (hs k) (by rw [← map_mul,he,map_one])


theorem two (h : R.sig.kind = .M) (hn : 0 < R.sig.p) :
    ∃ z : R.G, z ≠ 1 ∧ ∀ g : R.G, rep R g = 1 ↔ g = 1 ∨ g = z := by
  obtain ⟨k,_,he,hm⟩ := obstruction c h hn
  obtain ⟨v,hv⟩ : ∃ g, rep R g = k := R.onto k
  have hd : rep R (v*v) = 1 := by rw [map_mul,hv,he]
  obtain ⟨z,hz⟩ := small c
  have he' := (hz _ hd).resolve_left (hm _ hv)
  refine ⟨z,fun e ↦ hm _ hv (he'.trans e),fun g ↦ ⟨hz g,?_⟩⟩
  rintro (rfl|rfl)
  · exact map_one _
  rwa [← he']

end BMSZ.Theory.SiegelScope
