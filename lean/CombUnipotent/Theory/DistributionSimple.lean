import CombUnipotent.Theory.DistributionIsomorphism

/-! # A small indexing type for all irreducible characters -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Langlands (pull)
open UnitaryLift (ShortExact)

namespace CharacterSpace
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {G H : Type} [Group G] [Group H]
    {X : CharacterSpace G} {I : Type}

omit hCharacterAdditive in
theorem simple_match (hx : X ∈ D.characters G)
    {U V : Action G} (hu : U ∈ X.cw) (hv : V ∈ X.cw)
    (su : U.Simple) (sv : V.Simple) (h : X.trace U = X.trace V) :
    Nonempty (Action.Match U V) := by
  by_contra hn
  let p : Bool → Action G := fun b ↦ if b then V else U
  have sep : ∀ i j, ∀ e : (p i).V ≃L[ℂ] (p j).V,
      (p i).Intertwines (p j) e.toContinuousLinearMap → i = j := by
    rintro (_|_) (_|_) e he
    · rfl
    · exact (hn ⟨GoodTower.matchOfEquiv e he⟩).elim
    · refine (hn ⟨GoodTower.matchOfEquiv e.symm ?_⟩).elim
      intro g v
      apply e.injective
      rw [e.apply_symm_apply]
      exact ((show e (V.act g (e.symm v)) = U.act g (e (e.symm v)) from
        he g (e.symm v)).trans (by rw [e.apply_symm_apply])).symm
    · rfl
  have hi := hCharacterIndependent.out X hx Bool p
    (by rintro (_|_);exact hu;exact hv) (by rintro (_|_);exact su;exact sv) sep
  exact Bool.false_ne_true (hi.injective (a₁ := false) (a₂ := true) h)

def Spectrum (X : CharacterSpace G) :=
  {θ : X.test →ₗ[ℂ] ℂ // ∃ U ∈ X.cw, U.Simple ∧ X.trace U = θ}

variable (hx : X ∈ D.characters G)

def spectrum (hc : ∀ {U V W : Action G}, ShortExact U V W → V ∈ X.cw → U ∈ X.cw)
    (hx : X ∈ D.characters G) : X.Block X.Spectrum where
  π i := i.property.choose
  member i := i.property.choose_spec.1
  simple i := i.property.choose_spec.2.1
  separate i j e he := Subtype.ext <| i.property.choose_spec.2.2.symm.trans <|
    (trace_match hx hc i.property.choose_spec.1 j.property.choose_spec.1
      (GoodTower.matchOfEquiv e he)).trans j.property.choose_spec.2.2

end CharacterSpace

end BMSZ.Theory
