import CombUnipotent.Theory.DistributionExact
import CombUnipotent.Theory.DistributionFiltered
import CombUnipotent.Theory.ActionMatch

/-! # Trace arguments with explicit character hypotheses -/

namespace BMSZ.Theory.CharacterSpace
open BMSZ.Theory BMSZ.Theory.CharacterSpace BMSZ.Theory.UnitaryLift
open scoped Classical

/-- Equal characters of two simple objects force an actual match. -/
theorem match_of_independent {G : Type} [Group G] {A : CharacterSpace G} (i : A.Independent)
    {U V : Action G} (hu : U ∈ A.cw) (hv : V ∈ A.cw) (su : U.Simple) (sv : V.Simple)
    (h : A.trace U = A.trace V) :
  Nonempty (Action.Match U V) := by
  classical
  by_contra hnm
  let p : Bool → Action G := fun b => if b then V else U
  have hp_cw : ∀ b, p b ∈ A.cw := by
    intro b
    cases b with
    | false => exact hu
    | true => exact hv
  have hp_simple : ∀ b, (p b).Simple := by
    intro b
    cases b with
    | false => exact su
    | true => exact sv
  have hp_eq : ∀ j k, ∀ e : (p j).V ≃L[ℂ] (p k).V,
      (p j).Intertwines (p k) e.toContinuousLinearMap → j = k := by
    intro b c e he
    cases b with
    | false =>
        cases c with
        | false => rfl
        | true =>
            have hm : Action.Match U V := GoodTower.matchOfEquiv e he
            exact (hnm ⟨hm⟩).elim
    | true =>
        cases c with
        | false =>
            have hm : Action.Match V U := GoodTower.matchOfEquiv e he
            exact (hnm ⟨hm.symm⟩).elim
        | true => rfl
  have hi : LinearIndependent ℂ (A.trace ∘ p) :=
    i Bool p hp_cw hp_simple hp_eq
  have hab : (A.trace ∘ p) false = (A.trace ∘ p) true := by
    change A.trace U = A.trace V
    exact h
  exact Bool.false_ne_true (hi.injective (a₁ := false) (a₂ := true) hab)

/-- Prove independence on the spectrum by evaluating additivity at matches. -/
theorem independent_spectrum {G : Type} [Group G] {A : CharacterSpace G}
    (a : A.Additive) (i : A.Independent) (c : A.ClosedUnderSubobjects) :
  LinearIndependent ℂ (fun x : A.Spectrum ↦ x.val) := by
  classical
  let p := fun x : A.Spectrum ↦ x.property.choose
  have hmem : ∀ x : A.Spectrum, p x ∈ A.cw :=
    fun x ↦ x.property.choose_spec.1
  have hsimple : ∀ x : A.Spectrum, (p x).Simple :=
    fun x ↦ x.property.choose_spec.2.1
  have htrace : ∀ x : A.Spectrum, A.trace (p x) = x.val :=
    fun x ↦ x.property.choose_spec.2.2
  have hsep : ∀ j k : A.Spectrum, ∀ e : (p j).V ≃L[ℂ] (p k).V,
      (p j).Intertwines (p k) e.toContinuousLinearMap → j = k := by
    intro j k e he
    let m := GoodTower.matchOfEquiv e he
    have hu : p j ∈ A.cw := hmem j
    have hv : p k ∈ A.cw := hmem k
    have hz : nullAction G ∈ A.cw := c (ofMatch m) hu
    have htr := a.2 _ hz _ hu _ hv (ofMatch m)
    have hzero := a.1 _ hz (null_v G)
    rw [hzero, zero_add] at htr
    apply Subtype.ext
    exact (htrace j).symm.trans (htr.trans (htrace k))
  have hli := i A.Spectrum p hmem hsimple hsep
  have hcomp : A.trace ∘ p = fun x : A.Spectrum ↦ x.val := by
    funext x
    change A.trace (p x) = x.val
    exact htrace x
  rw [hcomp] at hli
  exact hli

/-- Record the multiplicities along a specified filtration. -/
theorem trace_of_filtration {G I : Type} [Group G] {A : CharacterSpace G} (a : A.Additive)
    {π : I → Action G} {V : Action G} {w : I →₀ ℕ} (u : A.Filtration π V w) :
  A.trace V = A.record π (complexify w) := by
  induction u with
  | zero h e =>
      simpa [complexify] using a.1 _ h e
  | step j t h f seq ih =>
      rw [complexify_succ j, map_add, record_single j, ← ih]
      exact a.2 _ t.member _ h _ f seq

/-- Use the designated normalized model and transfer only the given expansion. -/
theorem parabolic_expansion {G M I J : Type} [Group G] [Group M] {p : Parabolic M G} (t : p.Formula)
    (b : p.source.Block J) (d : p.target.Block I) {U : Action M} {V : Action G}
    (e : (U, V) ∈ p.models) {u : J →₀ ℂ} {v : I →₀ ℂ} (h : p.source.trace U = b.expand u)
    (m : p.transfer (b.expand u) = d.expand v) :
  p.target.trace V = d.expand v := by
  have htr : p.target.trace V = p.transfer (p.source.trace U) :=
    LinearMap.ext (fun f ↦ t U V e f)
  rw [htr, h, m]

end BMSZ.Theory.CharacterSpace
