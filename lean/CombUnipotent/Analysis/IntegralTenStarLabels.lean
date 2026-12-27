import CombUnipotent.MYD.StarMarkProgram
import CombUnipotent.CountingProof.QuaternionicCoefficients
import CombUnipotent.CountingProof.QuaternionicDescent
import CombUnipotent.Analysis.IntegralTenRead

/-! # Quaternionic labels and the missing balanced-pair exclusion -/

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

structure Label (S : Stage) (γ : RootType) (E : ILS) : Prop where
  kind : (γ = .C ∧ S.sig.kind = .Cstar) ∨ (γ = .D ∧ S.sig.kind = .Dstar)
  input : OrbitInput S.rows γ
  quasi : DualPart.Quasi S.rows γ
  typed : MYD.Typed S.sig.kind E
  shape : HasShape E.unmark (bvCols S.rows γ)
  sign : S.signs = sig E.unmark
  cycle : S.cycle = MYD.generator E

variable (h : Label S γ E)
include h

theorem Label.star : quaternionic S.sig.kind := by
  rcases h.kind with ⟨_,hs⟩|⟨_,hs⟩ <;> rw [hs] <;> rfl

theorem Label.fibre : S.cycle ∈ fibreSpan S.sig.kind (bvCols S.rows γ) S.signs :=
  fibreSpan_mem ⟨E,h.typed,h.shape,h.sign.symm,h.cycle.symm⟩

theorem Label.visible : S.cycle ≠ 0 := by
  rw [h.cycle,MYD.generator,Finsupp.single_ne_zero]
  exact one_ne_zero

theorem Label.size : S.sig.dim = (bvCols S.rows γ).sum := by
  change S.signs.1 + S.signs.2 = _
  rw [h.sign,sig_total,h.shape.size (bvCols_spec h.input).sorted]

theorem Label.dim : S.sig.dim = orbitDim S.rows γ :=
  h.size.trans (bvCols_spec h.input).dimension

theorem Label.no_tie (hc : γ = .C) : balancedHead S.rows = false := by
  have hp := h.input.positive
  have he := h.quasi 0
  rw [hc] at he
  simp only [DualPart.row,h.input.regular,RootType.pairStart] at he
  cases hs : S.rows with
  | nil => rfl
  | cons x xs =>
    rw [hs] at hp he
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hx : 0 < x := hp _ (by simp)
      simp [balancedHead]
      intro heq
      subst y
      simp at he
      omega

end Star

end InductionStep

end BMSZ.Analysis.SectionTen
