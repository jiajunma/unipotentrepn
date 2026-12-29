import CombUnipotent.Howe.AlgebraicArrows

/-!
# Simple quotients above a prescribed proper invariant subspace

The ascending chain condition suffices here. In particular this step
does not depend on finite compact multiplicities of the full lift.
-/

noncomputable section
namespace BMSZ.AC.HC

open ClassicalSpace ClassicalSpace.PolarOrbit
variable {V X G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q}
  {M : HC s X}

theorem maximal_above (h : WellFounded ((· > ·) : M.Parts → _ → Prop))
    (L : M.Parts) (hl : L.val ≠ ⊤) :
    ∃ U : M.Parts, L ≤ U ∧ U.val ≠ ⊤ ∧ (quotient U.prop).Irreducible := by
  let S : Set M.Parts := {U | L ≤ U ∧ U.val ≠ ⊤}
  obtain ⟨U,⟨hu,ht⟩,hm⟩ := h.has_min S ⟨L,le_rfl,hl⟩
  refine ⟨U,hu,ht,Submodule.Quotient.nontrivial_iff.mpr ht,?_⟩
  intro W hW
  let D : M.Parts := ⟨W.comap U.val.mkQ,(projection U.prop).comap hW⟩
  have hi := Submodule.comap_injective_of_surjective U.val.mkQ_surjective
  by_cases he : D.val = ⊤
  · exact Or.inr (hi (he.trans (Submodule.comap_top _).symm))
  have hb : U.val = (⊥ : Submodule ℂ (X ⧸ U.val)).comap U.val.mkQ := by
    rw [Submodule.comap_bot,Submodule.ker_mkQ]
  have hd : U.val ≤ D.val := by
    rw [hb]
    exact Submodule.comap_mono bot_le
  have eq : U.val = D.val := hd.eq_of_not_lt fun hg ↦ hm D ⟨hu.trans hd,he⟩ hg
  exact Or.inl (hi (eq.symm.trans hb))

def quotientArrow (L : M.Parts) : M.arrows (quotient L.prop) :=
  ⟨L.val.mkQ,projection L.prop⟩

theorem quotientArrow_ne {L : M.Parts} (hl : L.val ≠ ⊤) : quotientArrow L ≠ 0 := by
  intro he
  have hz : L.val.mkQ = 0 := congrArg Subtype.val he
  exact hl (by rw [← Submodule.ker_mkQ L.val,hz,LinearMap.ker_zero])

end BMSZ.AC.HC
