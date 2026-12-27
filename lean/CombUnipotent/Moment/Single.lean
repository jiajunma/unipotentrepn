import CombUnipotent.Moment.Coordinates

/-! # The algebraic centralizer and pointwise stabilizer in endomorphism coordinates -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Mode
open ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

variable (m : Mode) [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

def matrix (H : Subgroup (V ≃ₗ[ℂ] V)) (a : H) := a.val.toLinearMap

theorem affine_of_closed (H : Subgroup (V ≃ₗ[ℂ] V)) (h : H ≤ m.group C)
    (hc : @IsClosed _ (Zariski.topology _) (Set.range (matrix H))) : AffineGroup (matrix H) where
  faithful := fun _ _ e ↦ Subtype.ext (LinearEquiv.ext (fun x ↦ LinearMap.congr_fun e x))
  closed := hc
  mul := ⟨_,Regular.fst.compose Regular.snd,fun _ _ ↦ rfl⟩
  inv := ⟨_,Regular.linear (C.bilAdjoint C),fun a ↦ m.inverse_linear C (h a.prop)⟩

theorem affine_group : AffineGroup (matrix (m.group C)) := by
  apply m.affine_of_closed C _ le_rfl
  have he : Set.range (matrix (m.group C)) = {a | m.equations C a} := by
    ext a
    change _ ↔ m.equations C a
    rw [m.equations_iff]
    exact ⟨fun ⟨b,h⟩ ↦ ⟨b.val,b.prop,h⟩,fun ⟨b,h,k⟩ ↦ ⟨⟨b,h⟩,k⟩⟩
  rw [he]
  exact m.closed_equations C (Regular.linear LinearMap.id)

theorem affine_central (e : Module.End ℂ V) : AffineGroup (matrix (m.central C e)) := by
  apply m.affine_of_closed C (m.central C e) inf_le_left
  let : TopologicalSpace (Module.End ℂ V) := Zariski.topology _
  have he : Set.range (matrix (m.central C e)) =
      Set.range (matrix (m.group C)) ∩ {a | e ∘ₗ a = a ∘ₗ e} := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨⟨⟨b.val,b.prop.1⟩,rfl⟩,LinearMap.ext b.prop.2⟩
    · rintro ⟨⟨b,rfl⟩,h⟩
      exact ⟨⟨b.val,b.prop,fun x ↦ LinearMap.congr_fun h x⟩,rfl⟩
  rw [he]
  let i := Regular.linear (LinearMap.id (R := ℂ) (M := Module.End ℂ V))
  exact (m.affine_group C).closed.inter (((Regular.const e).compose i).equal
    (i.compose (Regular.const e)))

omit [FiniteDimensional ℂ V] in
theorem affine_right (f : V →ₗ[ℂ] W) : AffineGroup (matrix (m.right C D f)) := by
  apply m.affine_of_closed D _ (fun b h ↦ ((m.right_iff C D f b).mp h).1)
  let : TopologicalSpace (Module.End ℂ W) := Zariski.topology _
  have he : Set.range (matrix (m.right C D f)) =
      Set.range (matrix (m.group D)) ∩ {a | a ∘ₗ f = f} := by
    ext a
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨h,k⟩ := (m.right_iff C D f _).mp b.prop
      exact ⟨⟨⟨b.val,h⟩,rfl⟩,LinearMap.ext k⟩
    · rintro ⟨⟨b,rfl⟩,h⟩
      exact ⟨⟨b.val,(m.right_iff C D f _).mpr ⟨b.prop,fun x ↦ LinearMap.congr_fun h x⟩⟩,rfl⟩
  rw [he]
  exact (m.affine_group D).closed.inter
    (((Regular.linear LinearMap.id).compose (Regular.const f)).equal (Regular.const f))

end Mode

end BMSZ.Moment
