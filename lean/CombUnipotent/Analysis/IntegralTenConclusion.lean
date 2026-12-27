import CombUnipotent.Analysis.IntegralTenTransport
import CombUnipotent.Analysis.IntegralEquality

/-! # The comparison, irreducibility and annihilator in the induction step -/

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
variable {Y : Type u} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]
  {r : G →* (Y →L[ℂ] Y)} {q : X →L[ℂ] Y}
open RadialPolynomial
variable {n : ℕ} {c η : ℝ} {Ξ : Coord n → ℝ} {α : Type*} {a : G → Coord n}
  {W : Type*} [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] {geo : Geometry a α}
  {σ : G → W →L[ℂ] W}
variable {F : Layers V X} {u : Three}

/-- The conclusion for the particular smooth space and its indicated pairing. -/
structure Conclusion (A : Associated.{u} G) (v : MarkedCycle)
    (t : G →* (X →L[ℂ] X)) (d : R →ₐ[ℂ] Module.End ℂ X) (I : Set R)
    (geo : Geometry a α) (c η : ℝ) (Ξ : Coord n → ℝ)
    (σ : G → W →L[ℂ] W) (C : Pairing X W) (B : Form X) : Prop where
  nonzero : Nontrivial X
  simple : Positive.Irreducible (fun g ↦ (t g).toLinearMap)
  positive : UnitaryForm (fun g ↦ t g) B
  cycle : A.has t v
  visible : v ≠ 0
  ann : annihilator d = I
  paired : QuotientDual.Paired (fun g ↦ t g) σ C
  growth : Bounded geo c η Ξ (fun g ↦ t g) C

variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
variable [SecondCountableTopology K]
variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
  [FirstCountableTopology X] [T2Space X]
  (hc : @CompleteSpace X (IsTopologicalAddGroup.rightUniformSpace _))
  (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
  (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints)

include dk hc hs hsep in
theorem theorem_10_9 (h : Primitive A D i ι χ I P O)
    (hd : Compatible D t d) (hz : Infinitesimal d ι χ)
    (hF : Layers.Good P i t F) (hu : Howe t) (hm : IrreducibleMultiplicity i t)
    (ht : A.has t u.full) (hr : A.has r u.integral) (e : u.agree v) (hv : v ≠ 0)
    (ho : IsOpenMap q) (hq : Function.Surjective q) (he : ∀ g x, q (t g x) = r g (q x))
    {B' : Form Y} {C : Pairing Y W}
    (b : UnitaryForm (fun g ↦ r g) B') (p : QuotientDual.Paired (fun g ↦ r g) σ C)
    (g : Bounded geo c η Ξ (fun g ↦ r g) C) :
    Conclusion A v t d I geo c η Ξ σ (C.comp q.toLinearMap) (transported q B') ∧
    Positive.Irreducible (fun g ↦ (r g).toLinearMap) ∧
    ∃ l : X ≃L[ℂ] Y, (∀ x, l x = q x) ∧ ∀ g x, l (t g x) = r g (l x) := by
  rw [e.2.1] at ht
  rw [e.1] at hr
  have hf := noetherian (dk := dk) hF hs hsep hc
  obtain ⟨l,hl,hg⟩ := h.identify hd hz hf ht hr ho hq he
  have hi : Function.Injective q := (show ⇑l = ⇑q from funext hl) ▸ l.injective
  have hb := pull_unitary b hi he
  have ha := irreducible_of_good (dk := dk) hc hs hsep hF hu hm hb
  have hn := Associated.nonzero ht hv
  have hk := h.lemma_10_8 (dk := dk) hc hs hsep ht hn ha hd hz
  exact ⟨⟨hn,ha,hb,ht,hv,hk.1,pull_paired p hi hq he,pull_bound g he⟩,
    push_irreducible ha hq he,l,hl,hg⟩

end InductionStep

end BMSZ.Analysis.SectionTen
