import CombUnipotent.AC.HCStrict
import CombUnipotent.AC.Weighted

/-!
# Exact transport of a good filtration and its graded terms

Use the map induced by the image filtration, and exhibit its inverse
on sections. Thus every individual symbol, as well as the graded
module, is compared with its counterpart on the second space.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment
open scoped Classical
variable {V X Y G : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (F : Layers V X) (e : X ≃ₗ[ℂ] Y)

theorem move_act (a : Coordinate V) (x : X) :
    e.toLinearMap (F.act a x) = e.conj (F.act a) (e.toLinearMap x) := by
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]

def moveLayers : Layers V Y :=
  F.image e.toLinearMap (fun a ↦ e.conj (F.act a)) (move_act F e)

theorem forward_layers : Layers.Maps F (moveLayers F e) e.toLinearMap :=
  F.maps e.toLinearMap _ (move_act F e)

theorem backward_layers : Layers.Maps (moveLayers F e) F e.symm.toLinearMap := by
  constructor
  · rintro n _ ⟨x,hx,rfl⟩
    simpa only [SetLike.mem_coe,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] using hx
  intro a y
  change e.symm (e.conj (F.act a) y) = F.act a (e.symm y)
  rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply]

def gradedTransport : F.Gr ≃ₗ[Poly V] (moveLayers F e).Gr where
  __ := (forward_layers F e).induced
  invFun := (backward_layers F e).induced
  left_inv := by
    intro x
    obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
    change (backward_layers F e).induced ((forward_layers F e).induced (F.lower.mkQ z)) = _
    rw [Layers.Maps.induced_mk,Layers.Maps.induced_mk]
    exact congrArg F.lower.mkQ (Subtype.ext (funext fun i ↦ e.symm_apply_apply (z.val i)))
  right_inv := by
    intro x
    obtain ⟨z,rfl⟩ := (moveLayers F e).lower.mkQ_surjective x
    change (forward_layers F e).induced
      ((backward_layers F e).induced ((moveLayers F e).lower.mkQ z)) = _
    rw [Layers.Maps.induced_mk,Layers.Maps.induced_mk]
    exact congrArg (moveLayers F e).lower.mkQ
      (Subtype.ext (funext fun i ↦ e.apply_symm_apply (z.val i)))

theorem gradedTransport_term (n : ℕ) (x : F.space n) :
    gradedTransport F e (F.term n x) =
      (moveLayers F e).term n ⟨e x.val,(forward_layers F e).level n _ x.prop⟩ := by
  change (forward_layers F e).induced (F.lower.mkQ (F.pureSection n x)) = _
  rw [Layers.Maps.induced_mk]
  apply congrArg (moveLayers F e).lower.mkQ
  apply Subtype.ext
  funext j
  change e (if j = n then x.val else 0) = if j = n then e x.val else 0
  split <;> simp

theorem Good.move {F : Layers V X} {r : G → Module.End ℂ X} (h : Good F r)
    (e : X ≃ₗ[ℂ] Y) : Good (moveLayers F e) (fun g ↦ e.conj (r g)) := by
  have hf (n) : FiniteDimensional ℂ ((moveLayers F e).space n) := by
    have := h.finite n
    change FiniteDimensional ℂ ((F.space n).map e.toLinearMap)
    infer_instance
  refine ⟨hf,?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨n,hx⟩ := h.exhaustive x
    exact ⟨n,x,hx,rfl⟩
  · rintro g n _ ⟨x,hx,rfl⟩
    refine ⟨_,h.stable g n x hx,?_⟩
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
  have := h.fg
  exact ((moveLayers F e).finite_iff_recurrence hf).mp
    (F.image_finite e.toLinearMap _ (move_act F e))

theorem gradedTransport_equivariant {r : G → Module.End ℂ X} (h : Good F r)
    (g : G) (x : F.Gr) :
    gradedTransport F e (h.graded g x) = (h.move e).graded g (gradedTransport F e x) := by
  refine HC.equivariant (forward_layers F e) h (h.move e) ?_ g x
  intro k v
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]

end BMSZ.AC
