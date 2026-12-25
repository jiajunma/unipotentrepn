import CombUnipotent.Orbit.JordanDimension
import CombUnipotent.Orbit.BalancedSpace
import CombUnipotent.Orbit.PrimitiveType

/-! # Stable representatives of the primitive quotient -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Hermitian Jordan

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V} {n : ℕ}

theorem square_exists (C : ClassicalSpace V) : ∃ q, JSquare q C.J := by
  have h : C.ε*C.d * (C.ε*C.d) = 1 := by rw [mul_mul_mul_comm,C.ε_sq,C.d_sq,mul_one]
  rcases mul_self_eq_one_iff.mp h with hh|hh
  · exact ⟨false,.of_classical hh⟩
  · exact ⟨true,.of_classical hh⟩

theorem RealElement.stable_rad (h : RealElement C T) (n : ℕ) :
    Stable C.J ((h.form n).rad (ker (T^(n+1)))) := by
  intro x hx
  refine ⟨h.stable_ker _ x hx.1,?_⟩
  intro y hy
  obtain ⟨y,rfl⟩ := C.J_surjective y
  rw [h.form_J,hx.2 y ((h.J_mem_ker _ _).mp hy),map_zero,mul_zero]

namespace Jordan

/-- Representatives for the primitive multiplicity space. -/
structure RealHead (h : RealElement C T) (n : ℕ) (P : Submodule ℂ V) : Prop extends Head T n P where
  stable : Stable C.J P
  regular : (h.form n).rad P = ⊥

theorem real_head [FiniteDimensional ℂ V] (h : RealElement C T) (n : ℕ) : ∃ P, RealHead h n P := by
  obtain ⟨_,hj⟩ := square_exists C
  obtain ⟨P,_,hp,hd,he,hr⟩ := reduce_rad hj (h.stable_ker _) (h.stable_rad n)
  rw [primitive_rad] at hd he
  exact ⟨P,⟨hd,he⟩,hp,hr⟩

namespace RealHead
variable {h : RealElement C T} (a : RealHead h n P)

theorem surjective : Function.Surjective a.stable.op := by
  obtain ⟨_,hj⟩ := square_exists C
  exact (hj.restrict a.stable).surjective

def form (_ : RealHead h n P) : Hermitian P where
  B x y := (h.form n).B x.val y.val
  add _ _ _ := (h.form n).add _ _ _
  smul _ _ _ := (h.form n).smul _ _ _
  herm _ _ := (h.form n).herm _ _

theorem nondegenerate (x : P) (hx : ∀ y, a.form.B x y = 0) : x = 0 := by
  have hz : x.val ∈ (h.form n).rad P := ⟨x.prop,fun y hy ↦ hx ⟨y,hy⟩⟩
  rw [a.regular] at hz
  exact Subtype.ext hz

variable [FiniteDimensional ℂ V]
include a

theorem index_le (δ : ℝ) : (h.form n).index δ P ≤ (h.form n).index δ (ker (T^(n+1))) :=
  monotone δ LinearMap.id (fun _ hx ↦ a.le hx) (fun _ _ ↦ rfl)

theorem indices : (h.form n).indices P = h.pair n := by
  have hp := a.index_le 1
  have hq := a.index_le (-1)
  have hz := (h.form n).index_rank P
  rw [a.regular,finrank_bot] at hz
  have hm := a.dim
  have hs := h.pair_size n
  simp only [RealElement.pair,Hermitian.indices,Prod.mk.injEq] at hs ⊢
  omega

end RealHead
end Jordan
end BMSZ.Orbit
