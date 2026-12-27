import CombUnipotent.Theory.GoodParameterCategory

/-! # The two sign operations depend only on the real form -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

theorem no_twist {G : Type} [Group G] (X : Action G) : GoodTower.twist 1 X = X := by
  have h : (GoodTower.twist 1 X).act = X.act := by
    ext g x
    change (1 : ℂ) • X.act g x = _
    rw [one_smul]
    rfl
  have eq (ρ : Representation ℂ G X.V) (hc : ∀ g, Continuous (ρ g)) (e : ρ = X.act) :
      {X with act := ρ, cont := hc} = X := by subst ρ; rfl
  exact eq _ (GoodTower.twist 1 X).cont h

def value (S : Stage) (n : Bool) (g : S.G) : ℂ :=
  if n then S.negativeDet g else S.det g

theorem localSign (S : Stage) (d : S.toClassicalGroup.CoverData) (n : Bool) :
    ∃ ψ : UnitaryCharacter S.G, (∀ g, ψ.val g * ψ.val g = 1) ∧
      (OrthogonalSign S → ∀ k : S.native.K, ψ.val k.val = value S n k.val) := by
  by_cases h : OrthogonalSign S
  · cases n with
    | false => exact ⟨FinalTwist.determinant S,FinalTwist.square S,fun _ _ ↦ rfl⟩
    | true =>
      obtain ⟨ψ,hs,hk⟩ := negative_character S d h
      exact ⟨ψ,hs,fun _ ↦ hk⟩
  exact ⟨UnitaryCharacter.trivial _,fun _ ↦ one_mul _,fun e ↦ False.elim (h e)⟩

namespace Catalog
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered D) (k : Parameter)

variable {b} (a : b.Categories)

include a in
theorem signAt (s : Kind) (z : Signs) (n : Bool) :
    ∃ χ : M.G s z →* ℂ, (∀ g, χ g * χ g = 1) ∧ (M.atlas s z).Closed χ ∧
      ∀ (xs : DualPart) (o : OrbitInput xs (root s)) (j : Counting.Form xs s z),
        let i : Parameter := ⟨xs,s,z,o,j⟩
        OrthogonalSign (b.stage i) → ∀ u : (b.stage i).native.K,
          χ ((b.realForm i).chart u.val) = value (b.stage i) n u.val := by
  by_cases h : Parameter.Valid s z
  · let i : Parameter := ⟨h.choose,s,z,h.choose_spec.1,h.choose_spec.2⟩
    obtain ⟨ψ,hs,hk⟩ := localSign (b.stage i) (b.realForm i).cover n
    refine ⟨ψ.val.comp (b.realForm i).chart.symm.toMonoidHom,fun _ ↦ hs _,
      (a s z h).twists ψ hs,?_⟩
    intro xs o j l e u
    change ψ.val ((b.realForm i).chart.symm ((b.realForm i).chart u.val)) = _
    exact (congrArg ψ.val ((b.realForm i).chart.symm_apply_apply u.val)).trans (hk e u)
  exact ⟨1,fun _ ↦ one_mul _,fun X hX ↦ by rwa [no_twist],
    fun xs o j ↦ False.elim (h ⟨xs,o,j⟩)⟩

end Catalog

end BMSZ.Theory.GoodParameter
