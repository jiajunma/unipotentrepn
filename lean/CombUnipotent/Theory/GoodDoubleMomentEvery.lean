import CombUnipotent.Theory.GoodDoubleMomentDiagram

/-! # A common weight region at every signature, twist and residual term -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open Analysis.SectionTen
variable {S A : Stage} {x : ℕ} {X : Smooth A} {U R : ClassicalGroup}
    (d : Successor S A x) (P : Program S A)
    (F : ClassicalGroup.Family A.toClassicalGroup U R S.sig.kind P.orbit A.signs)
    (b : Witness X)

include d F in
theorem region_budget {θ φ : ℝ} (w : Region θ φ) : Budget (Orbit.kappa S.sig.kind P.orbit.sum (A.signs.1+A.signs.2))
    A.order θ φ := by
  let k : Cases S.sig.kind P.orbit := ⟨P.index,P.in_tests⟩
  have h := F.split P.setup P.member k
  have hn : (F.S k).sig.dim = S.sig.dim :=
    congrArg (fun t : ℕ × ℕ ↦ t.1 + t.2) (F.signs k)
  have hh := h.kappa
  rw [F.kind,hn] at hh
  have he := amount d (hn ▸ h.size)
  rw [hh] at he
  exact ⟨w.source,w.middle,by linarith [w.source,w.total],w.total.trans_le he⟩

/-- Uniformity includes every unitary twist of the source. The seminorms
and their constants belong to the individual coefficient spaces. -/
structure Every : Prop where
  forms : ∀ k (χ : UnitaryCharacter A.G), ControlledDiagram (F.d k) χ X.π b.pair A.order
  terms : S.sig.kind = .Cstar → ∀ {ι : Type} (Z : F.Residue ι) (r : ι)
    (χ : UnitaryCharacter A.G), ControlledDiagram (Z.d r) χ X.π b.pair A.order

include d in
theorem every : Every P F b := by
  refine ⟨fun k χ ↦ ?_,?_⟩
  · apply diagram_of_weights
    intro θ φ w
    exact split_model _ _ X.strong b.bound (F.split P.setup P.member k) (region_budget d P F w)
  intro hc ι Z r χ
  apply diagram_of_weights
  intro θ φ w
  let k : Cases S.sig.kind P.orbit := ⟨P.index,P.in_tests⟩
  have hn : (F.S k).sig.dim = S.sig.dim :=
    congrArg (fun t : ℕ × ℕ ↦ t.1 + t.2) (F.signs k)
  exact smaller_model (Z.d r) χ X.strong b.bound (F.split P.setup P.member k)
    ((F.kind k).trans hc) (Z.kind r) ((Z.size r).trans (hn.trans P.dim).symm) (region_budget d P F w)

end BMSZ.Theory.GoodDoubleMoment
