import CombUnipotent.Cayley.Projection
import CombUnipotent.Orbit.ParabolicForm

/-! # Conjugation by J stabilizes the Levi group and gives invariant orthogonal complements -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
open Reflection

theorem twist_exists (a : group t) : ∃ b : group t, ∀ x, a.val (C.J x) = C.J (b.val x) := by
  let u := j C a.val.toLinearMap
  have hu (x : V) : u (C.J x) = C.J (a.val x) := on_J C a.val.toLinearMap x
  have hb (x y : V) : C.B (u x) (u y) = C.B x y := by
    obtain ⟨x,rfl⟩ := C.J_surjective x
    obtain ⟨y,rfl⟩ := C.J_surjective y
    rw [hu,hu,C.B_J,(member a).1.1,C.B_J]
  have hl (x : V) : C.L (u x) = u (C.L x) := by
    obtain ⟨x,rfl⟩ := C.J_surjective x
    rw [hu,← C.comm,(member a).1.2,← C.comm,hu]
  have hm : Normal.Matches t t a.val.toLinearMap := (member a).2
  let b := LinearEquiv.ofBijective u (JM.isometric_bijective hb)
  refine ⟨⟨b,⟨hb,hl⟩,hm.j_map⟩,fun x ↦ ?_⟩
  change a.val (C.J x) = C.J (u x)
  rw [← on_J,show j C u = a.val.toLinearMap from j_sq C _]
  rfl

def Stable (t : Normal C) (P : Submodule ℂ V) :=
  ∀ a : group t, ∀ x ∈ P, a.val x ∈ P

def dual (C : ClassicalSpace V) (P : Submodule ℂ V) := (P.map C.J).map C.L

def complement (C : ClassicalSpace V) (P : Submodule ℂ V) := C.B.orthogonal (dual C P)

variable {P : Submodule ℂ V}

theorem Stable.dual (h : Stable t P) : Stable t (Levi.dual C P) := by
  rintro a _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨b,hb⟩ := twist_exists a
  rw [← (member a).1.2,hb]
  exact ⟨_,⟨_,h b x hx,rfl⟩,rfl⟩

theorem Stable.complement (h : Stable t P) : Stable t (Levi.complement C P) := by
  intro a x hx y hy
  change C.B y (a.val x) = 0
  have hz := hx (a.val.symm y) (h.dual a⁻¹ y hy)
  change C.B (a.val.symm y) x = 0 at hz
  rw [← a.val.apply_symm_apply y,(member a).1.1,hz]

omit [FiniteDimensional ℂ V] in
theorem trivial_intersection {x : V} (hx : x ∈ P) (hy : x ∈ complement C P) : x = 0 := by
  by_contra h
  have hz : C.B (C.L (C.J x)) x = 0 := hy _ ⟨_,⟨_,hx,rfl⟩,rfl⟩
  have hp := C.pos x h
  rw [C.L_move,C.B_swap] at hz
  have hd : C.d ≠ 0 := fun h ↦ by have := C.d_sq; simp [h] at this
  have he : C.ε ≠ 0 := fun h ↦ by have := C.ε_sq; simp [h] at this
  have hq := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd)).resolve_left he
  simp [hq] at hp


theorem top_of_complement (h : complement C P = ⊥) : P = ⊤ := by
  have hd : dual C P = ⊤ := by
    rw [← BilinForm.orthogonal_orthogonal C.nondegenerate (Orbit.reflexive C) (dual C P)]
    change C.B.orthogonal (complement C P) = ⊤
    rw [h,BilinForm.orthogonal_bot]
  have hi : Function.Injective C.L := injective_iff_surjective.mpr (onto C)
  apply top_unique
  intro x _
  have he : C.L (C.J x) ∈ dual C P := by rw [hd]; trivial
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := he
  exact C.J_injective (hi he) ▸ hy

end Levi

end BMSZ.Cayley
