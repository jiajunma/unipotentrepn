import CombUnipotent.MYD.StarMarkProgram
import CombUnipotent.CountingProof.QuaternionicCoefficients
import CombUnipotent.CountingProof.QuaternionicDescent
import CombUnipotent.Analysis.IntegralTenStarLabels

/-! # The quaternionic descent in Lemma 10.10 and (4.22) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace Star
open DualPart _root_.Quaternionic

variable {S A : Stage} {x : ℕ} {xs : DualPart} {τ υ : PBP} {w : PPSet} {γ : RootType}
 {E : ILS}

variable (h : Label S γ E) (a : Label A γ.dualDescent E.tail) (hs : Successor S A x)
include h a hs

theorem lemma_10_10 :
    Good S.sig.kind (bvCols S.rows γ) A.sig.dim ∧
    momentDescent (bvCols S.rows γ) A.sig.dim = bvCols A.rows γ.dualDescent := by
  have hm : orbitDescent S.rows γ = A.rows := by rw [hs.rows]; rfl
  have hg : γ = .C ∨ γ = .D := h.kind.imp And.left And.left
  have hb := bv_good_quaternionic h.input hg h.no_tie
  rw [a.dim,← hm]
  exact ⟨⟨hb.1,by rw [ite_eq_left h.star]; exact hb.2⟩,(bv_moment_descent h.input).2⟩

theorem setup (hn : 2 ≤ S.sig.dim) : Setup S.sig.kind (bvCols S.rows γ) A.signs := by
  refine ⟨(lemma_10_10 h a hs).1,?_,h.size ▸ hn,?_,?_⟩
  · have hh : orthogonal S.sig.kind = orthogonal (ordinary γ) := by
      rcases h.kind with ⟨hc,hs⟩|⟨hc,hs⟩ <;> rw [hc,hs] <;> rfl
    rw [hh]
    exact partition_bv h.input
  · rw [← h.size]
    exact ((valid_iff (p := S.signs) (s := S.sig.kind)).mp S.sig.valid).2
  · rw [← hs.dual]
    exact A.sig.valid

def program (hn : 2 ≤ S.sig.dim) : Program S A where
  orbit := bvCols S.rows γ
  dim := h.size
  setup := setup h a hs hn
  member := by
    change A.cycle ∈ fibreSpan _ (momentDescent _ A.sig.dim) _
    rw [(lemma_10_10 h a hs).2,← hs.dual]
    exact a.fibre
  before := false
  after := false
  pre := by simp
  post := by simp
  step := by
    rw [h.cycle,a.cycle]
    have he := (starLift_tail h.star h.typed h.sign.symm).symm
    rcases h.kind with ⟨_,hk⟩|⟨_,hk⟩ <;> rw [hk] at he ⊢ <;> exact he
  visible := h.visible

end Star

end InductionStep

end BMSZ.Analysis.SectionTen
