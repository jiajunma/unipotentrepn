import CombUnipotent.Analysis.IntegralTenOrdinary

/-! # The two character exponents in (3.16) and (4.22) -/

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
namespace Ordinary
open DualPart

variable {S A : Stage} {x : ℕ} {xs : DualPart} {τ υ : PBP} {w : PPSet} {γ : RootType}

def pre (γ : RootType) (w : PPSet) :=
  decide ((γ = .C ∨ γ = .M) ∧ w.epsilon = 1)

def post (γ : RootType) (e : Fin 2) :=
  decide ((γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) ∧ e = 1)

theorem linear (γ : RootType) (p : Signs) (e : Fin 2) (w : PPSet) (v : MarkedCycle) :
    AC.linearStep γ p.1 p.2 e (if γ = .C ∨ γ = .M then w.epsilon else 0) v =
      outputMap (post γ e) (liftMap (ordinary γ) p (source v (pre γ w))) := by
  rw [liftMap_ordinary,← input_eq]
  by_cases h : γ = .C ∨ γ = .M <;>
    simp [AC.linearStep,post,pre,outputMap,inputMap,h]

variable (h : Label S τ w) (a : Label A υ (w.descend τ.γ))
  (hs : Successor S A x) (hd : τ.IsDescent υ) (hn : 2 ≤ S.sig.dim)

def program : Program S A where
  orbit := bvCols S.rows τ.γ
  dim := h.dim.trans (bvCols_spec h.input).dimension.symm
  setup := setup h a hs hd hn
  member := source_member h a hs hd
  before := pre τ.γ w
  after := post τ.γ τ.epsilon
  pre := by
    intro e
    rw [h.kind]
    rcases (of_decide_eq_true e).1 with he | he <;> rw [he] <;> simp [ordinary]
  post := by
    intro e
    rw [h.kind]
    rcases (of_decide_eq_true e).1 with he | he | he <;> rw [he] <;> simp [ordinary]
  step := by
    rw [h.cycle,a.cycle,h.kind,h.signature,hd.linear_cycle_step (h.nonempty hn)]
    exact linear _ _ _ _ _
  visible := h.visible

end Ordinary

end InductionStep

end BMSZ.Analysis.SectionTen
