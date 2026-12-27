import CombUnipotent.Theory.PrincipalFlagReality

/-! # The refined parabolic equals the actual complete flag stabilizer -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}
open FineMatrix (toCoord)
variable {g : G}

theorem mem (hg : Preserves D F e g) (hi : Preserves D F e g⁻¹) : g ∈ minimal D F e := by
  let p : D.parabolic F e := ⟨g,(D.mem_iff F e g).mpr ⟨flag hg,flag hi⟩⟩
  apply (FineRefine.mem_minimal D F e p).mpr
  intro j k l hkl
  change (D.levi F e p).val.val ⟨j,k⟩ ⟨j,l⟩ = 0
  rw [← D.realBlock_eq]
  exact vanishes hg (Prod.Lex.right _ hkl)

theorem preserves_iff (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b) (g : G) :
    g ∈ minimal D F e ↔ Preserves D F e g ∧ Preserves D F e g⁻¹ := by
  constructor
  · intro hg
    exact ⟨preserves (⟨g,hg⟩ : minimal D F e),preserves (⟨g,hg⟩ : minimal D F e)⁻¹⟩
  exact fun h ↦ mem h.1 h.2

theorem stabilizer (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b) (g : G) :
    g ∈ minimal D F e ↔ ∀ j, (level F e j).map (D.act g).val.toLinearMap = level F e j := by
  rw [preserves_iff]
  constructor
  · rintro ⟨hg,hi⟩ j
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact hg j v hv
    intro x hx
    refine ⟨_,hi j x hx,?_⟩
    rw [map_inv]
    exact (D.act g).val.apply_symm_apply x
  intro h
  constructor
  · intro j v hv
    rw [← h]
    exact ⟨v,hv,rfl⟩
  intro j v hv
  rw [← h] at hv
  obtain ⟨x,hx,rfl⟩ := hv
  rw [map_inv]
  exact ((D.act g).val.symm_apply_apply x).symm ▸ hx

end BMSZ.Theory.PrincipalFlag
