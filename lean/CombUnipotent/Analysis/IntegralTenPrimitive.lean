import CombUnipotent.Analysis.IntegralTenDirections

/-! # The two representation-theoretic inputs to Lemma 10.8 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}
variable {Z : Type*} {ι : Z → R} {χ : Z → ℂ}
variable {D : Directions G R}
variable {K : Type*} [Group K] {i : K →* G} {A : Associated.{u} G} {v w : MarkedCycle}
  {V J : Type*} [AddCommGroup V] [Module ℂ V] [Fintype J]
  {xs : DualPart} {P : Paths V G J} {O : OrbitRanks V xs} {I : Set R}

/-- On the fixed bounded category, require the graded definition of the weak
cycle, the BK annihilator theorem, and intersection of the graded support
with an open orbit in the case of this annihilator. -/
structure Primitive (A : Associated.{u} G) (D : Directions G R) (i : K →* G)
    (ι : Z → R) (χ : Z → ℂ) (I : Set R) (P : Paths V G J) (O : OrbitRanks V xs) : Prop where
  read : ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : G →* (X →L[ℂ] X)} {v : MarkedCycle}, A.has t v →
    ∀ F : Layers V X, Layers.Good P i t F → O.reads F.Gr (forget v)
  bk : ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : G →* (X →L[ℂ] X)} {v : MarkedCycle}
    {d : R →ₐ[ℂ] Module.End ℂ X}, A.has t v → Nontrivial X →
    BMSZ.Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap) → Compatible D t d →
    Infinitesimal d ι χ → algebraicAnn i t d = I
  vogan : ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : G →* (X →L[ℂ] X)} {v : MarkedCycle}
    {d : R →ₐ[ℂ] Module.End ℂ X}, A.has t v → Nontrivial X →
    BMSZ.Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap) → Compatible D t d →
    algebraicAnn i t d = I → ∃ (F : Layers V X), Layers.Good P i t F ∧
      ∃ j ∈ O.points, point (O.matrix j) ∈ Module.support (Poly V) F.Gr

theorem Primitive.algebraic (h : Primitive A D i ι χ I P O)
    (ha : A.has t v) (hn : Nontrivial X)
    (hr : BMSZ.Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap))
    (hd : Compatible D t d) (hz : Infinitesimal d ι χ) :
    algebraicAnn i t d = I ∧ v ≠ 0 := by
  have hb := h.bk ha hn hr hd hz
  obtain ⟨F,hF,j,hj,hx⟩ := h.vogan ha hn hr hd hb
  have := hF.good
  have hw := O.nonzero (h.read ha F hF) hj hx
  exact ⟨hb,fun e ↦ hw (by rw [e,map_zero])⟩

variable [TopologicalSpace K] [MeasurableSpace K] {dk : Measure K}
  [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K] [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
variable [SecondCountableTopology K]
variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
  [FirstCountableTopology X] [T2Space X]
  (hc : @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace _))
  (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
  (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)

include dk hc hs hsep in
theorem Primitive.lemma_10_8 (h : Primitive A D i ι χ I P O)
    (ha : A.has t v) (hn : Nontrivial X)
    (hr : BMSZ.Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap))
    (hd : Compatible D t d) (hz : Infinitesimal d ι χ) :
    annihilator d = I ∧ v ≠ 0 := by
  rw [← hd.derived.smooth (dk := dk) hc hs hsep]
  exact h.algebraic ha hn hr hd hz

end InductionStep

end BMSZ.Analysis.SectionTen
