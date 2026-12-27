import CombUnipotent.Theory.FinePhaseProjection

/-! # The symplectic compact Levi kernel acts trivially on the defining space -/

noncomputable section

namespace BMSZ.Theory.FinePhase
open Matrix Submodule
open scoped Classical InnerProductSpace RealInnerProductSpace

open BMSZ.Orbit
open GLPrincipal (Factors)
open GLUnitary (Piece)
variable {b : DualPart}
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open GLUnitary (standard project)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ}

/-- The chosen isotropic plane and its Cartan translate span. -/
def Spans (F : Frame C n) : Prop :=
  ∀ v : V, ∃ x y, v = F.inl x + C.L (F.inl y)

theorem symplectic (n : ℕ) : Spans (Frame.symplecticFrame n) := by
  rintro ⟨x,y⟩
  refine ⟨x,-y,?_⟩
  change (x,y) = (x,0) + ((0 : ClassicalSpace.Coord n), - -y)
  simp

theorem classified {W : Type} [AddCommGroup W] [Module ℂ W] {E : ClassicalSpace W}
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (F : Frame C n)
    (hs : C.gradingSignature = E.gradingSignature) (hε : C.ε = E.ε) (hd : C.d = E.d)
    (h : Spans F) : Spans (F.classified hs hε hd) := by
  let u := Analysis.Symplectic.Classification.classify C E hs hε hd
  intro v
  obtain ⟨v,rfl⟩ := u.choose.surjective v
  obtain ⟨x,y,hv⟩ := h v
  refine ⟨x,y,?_⟩
  change u.choose v = u.choose (F.inl x) + E.L (u.choose (F.inl y))
  rw [hv,map_add,u.choose_spec.2.1]

theorem kernel (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)
    (hs : Spans F) (h : (D.parabolic F e).comap D.compact.subtype)
    (hp : projection D F e h = 1) : D.act h.val.val = 1 := by
  have hq := project_one _ (D.compactLevi_orth F e h) hp
  have hfix (x : ClassicalSpace.Coord n) : (D.act h.val.val).val (F.inl x) = F.inl x := by
    have he : D.Restricts F e h.val.val (D.compactLevi F e h) :=
      D.levi_restricts F e (FineSections.toParabolic _ _ h)
    rw [he,hq]
    change F.inl (FineMatrix.toCoord e 1 *ᵥ x) = _
    rw [map_one,one_mulVec]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  obtain ⟨x,y,rfl⟩ := hs v
  change (D.act h.val.val).val _ = F.inl x + C.L (F.inl y)
  have hL : (D.act h.val.val).val (C.L (F.inl y)) = C.L ((D.act h.val.val).val (F.inl y)) :=
    (h.val.property.2 (F.inl y)).symm
  rw [map_add,hfix,hL,hfix]

end BMSZ.Theory.FinePhase
