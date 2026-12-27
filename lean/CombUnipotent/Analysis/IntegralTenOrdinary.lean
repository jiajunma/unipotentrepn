import CombUnipotent.Analysis.IntegralTenLabels

/-! # Lemma 10.10 and the first-lift test from an actual descent -/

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

theorem descent_type (hd : τ.IsDescent υ) : τ.γ.IsLiftFrom υ.γ := by
  rw [hd.label]
  exact τ.isLiftFrom_nextType

theorem Label.descend (h : Label S τ w)
    (hs : S.rows = x :: A.rows) (hd : τ.IsDescent υ)
    (ha : A.sig.kind = S.sig.kind.dual) (hp : A.signs = υ.signature)
    (hc : A.cycle = (υ.cycle (w.descend τ.γ)).realize) :
    Label A υ (w.descend τ.γ) := by
  have hi := h.input
  have ht := h.member
  rw [hs] at hi ht
  have hr := descent_input hi ht hd
  exact ⟨hr.1,hr.2,ha.trans ((congrArg Kind.dual h.kind).trans
    (descent_labels (dp := A.rows) (descent_type hd)).1.symm),hp,hc⟩

variable (h : Label S τ w) (a : Label A υ (w.descend τ.γ))
  (hs : Successor S A x) (hd : τ.IsDescent υ)
include h a hs hd

theorem sizes :
    A.sig.dim = orbitDim (orbitDescent S.rows τ.γ) τ.γ.dualDescent ∧
    bvCols A.rows υ.γ = bvCols (orbitDescent S.rows τ.γ) τ.γ.dualDescent := by
  have hm : orbitDescent S.rows τ.γ = A.rows := by rw [hs.rows]; rfl
  rw [hm]
  have he := (descent_labels (dp := A.rows) (descent_type hd)).2.1
  have hh := h.input.descent
  rw [hm] at hh
  exact ⟨a.dim.trans (((bvCols_spec a.input).dimension.symm.trans
    (congrArg List.sum he)).trans (bvCols_spec hh).dimension),he⟩

theorem lemma_10_10 :
    Good S.sig.kind (bvCols S.rows τ.γ) A.sig.dim ∧
    momentDescent (bvCols S.rows τ.γ) A.sig.dim = bvCols A.rows υ.γ := by
  rw [h.kind,(sizes h a hs hd).1,(sizes h a hs hd).2]
  exact ⟨good_bv h.input (fun _ ↦ by rw [hs.rows]; simp),(bv_moment_descent h.input).2⟩

theorem setup (hn : 2 ≤ S.sig.dim) : Setup S.sig.kind (bvCols S.rows τ.γ) A.signs := by
  have he := h.dim.trans (bvCols_spec h.input).dimension.symm
  refine ⟨(lemma_10_10 h a hs hd).1,?_,he ▸ hn,?_,?_⟩
  · rw [h.kind]
    exact partition_bv h.input
  · rw [← he]
    exact ((valid_iff (p := S.signs) (s := S.sig.kind)).mp S.sig.valid).2
  · rw [← hs.dual]
    exact A.sig.valid

theorem source_member :
    A.cycle ∈ fibreSpan S.sig.kind.dual
      (momentDescent (bvCols S.rows τ.γ) (A.signs.1 + A.signs.2)) A.signs := by
  change A.cycle ∈ fibreSpan _ (momentDescent _ A.sig.dim) _
  rw [(lemma_10_10 h a hs hd).2,← hs.dual]
  exact a.fibre

end Ordinary

end InductionStep

end BMSZ.Analysis.SectionTen
