import CombUnipotent.AC.HCInheritance

/-! # Simple objects and simple quotients of algebraic Harish-Chandra modules -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}

/-- Simplicity is tested using both actions, including every component. -/
def Irreducible (M : HC s X) : Prop :=
  Nontrivial X ∧ ∀ U : Submodule ℂ X, M.Invariant U → U = ⊥ ∨ U = ⊤

theorem bottom (M : HC s X) : M.Invariant ⊥ := by
  constructor <;> intro g x hx <;> simp only [Submodule.mem_bot] at hx ⊢ <;> rw [hx,map_zero]

theorem maximal [Nontrivial X] (h : M.FiniteLength) :
    ∃ U : M.Parts, U.val ≠ ⊤ ∧ (quotient U.prop).Irreducible := by
  let S : Set M.Parts := {U | U.val ≠ ⊤}
  obtain ⟨U,hU,hm⟩ := h.acc.has_min S ⟨⟨⊥,M.bottom⟩,bot_ne_top⟩
  refine ⟨U,hU,Submodule.Quotient.nontrivial_iff.mpr hU,?_⟩
  intro W hW
  let W' : M.Parts := ⟨W.comap U.val.mkQ,(projection U.prop).comap hW⟩
  have hi := Submodule.comap_injective_of_surjective U.val.mkQ_surjective
  by_cases ht : W'.val = ⊤
  · exact Or.inr (hi (ht.trans (Submodule.comap_top _).symm))
  have he : U.val = (⊥ : Submodule ℂ (X ⧸ U.val)).comap U.val.mkQ := by
    rw [Submodule.comap_bot,Submodule.ker_mkQ]
  have hl : U.val ≤ W'.val := by
    rw [he]
    exact Submodule.comap_mono bot_le
  have heq : W'.val = U.val :=
    (hl.eq_of_not_lt (fun hg ↦ hm W' ht hg)).symm
  exact Or.inl (hi (heq.trans he))

theorem Respects.comp {f : X →ₗ[ℂ] Y} {g : Y →ₗ[ℂ] Z}
    (h : Respects N R g) (k : Respects M N f) : Respects M R (g.comp f) :=
  ⟨fun a x ↦ (congrArg g (k.compact a x)).trans (h.compact a _),
    fun a x ↦ (congrArg g (k.lie a x)).trans (h.lie a _)⟩

theorem respects_id (M : HC s X) : Respects M M LinearMap.id :=
  ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

end BMSZ.AC.HC
