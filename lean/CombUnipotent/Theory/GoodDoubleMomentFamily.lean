import CombUnipotent.Theory.GoodDoubleMomentExhaustion

/-! # The uniform half-unit choice at every summand and exact-sequence term -/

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
theorem common : Budget (Orbit.kappa S.sig.kind P.orbit.sum (A.signs.1+A.signs.2))
    A.order (1/2) (1/2) := by
  let k : Cases S.sig.kind P.orbit := ⟨P.index,P.in_tests⟩
  have h := F.split P.setup P.member k
  have hn : (F.S k).sig.dim = S.sig.dim :=
    congrArg (fun t : ℕ × ℕ ↦ t.1 + t.2) (F.signs k)
  have hh := h.kappa
  rw [F.kind,hn] at hh
  exact half_budget d (hn ▸ h.size) hh

/-- The same exponent in the source and middle variable, for all real
forms, both input characters and all smaller quaternionic terms. -/
structure Uniform : Prop where
  forms : ∀ k, Applies (F.d k) (F.γ k) X.π b.pair A.order (1/2) (1/2)
  terms : S.sig.kind = .Cstar → ∀ {ι : Type} (Z : F.Residue ι) (r : ι)
    (χ : UnitaryCharacter A.G), Applies (Z.d r) χ X.π b.pair A.order (1/2) (1/2)

include d in
theorem uniform : Uniform P F b := by
  have w := common d P F
  refine ⟨fun k ↦ split_model _ _ X.strong b.bound (F.split P.setup P.member k) w,?_⟩
  intro hc ι Z r χ
  let k : Cases S.sig.kind P.orbit := ⟨P.index,P.in_tests⟩
  have hn : (F.S k).sig.dim = S.sig.dim :=
    congrArg (fun t : ℕ × ℕ ↦ t.1 + t.2) (F.signs k)
  exact smaller_model (Z.d r) χ X.strong b.bound (F.split P.setup P.member k)
    ((F.kind k).trans hc) (Z.kind r) ((Z.size r).trans (hn.trans P.dim).symm) w

end BMSZ.Theory.GoodDoubleMoment
