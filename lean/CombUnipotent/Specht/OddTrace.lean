import CombUnipotent.Specht.TwoCosets

/-! # Characters under conjugation by an odd signed permutation -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired
variable {K I V W : Type} [Fintype K] [Fintype I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem odd_double {a : SignedPerm K} (ha : parity a = -1) :
    Double (even K).subtype parity a := by
  refine ⟨Subtype.val_injective,parity_sq,fun g ↦ ?_,ha⟩
  exact ⟨by rintro ⟨x,rfl⟩; exact x.prop,fun h ↦ ⟨⟨g,h⟩,rfl⟩⟩

def carry (a : SignedPerm K) (x : even K) : even K :=
  ⟨a⁻¹*x.val*a,by
    rw [mem_even,map_mul,map_mul,parity_inv,mem_even.mp x.prop,mul_one,parity_sq]⟩

theorem carry_mul (a : SignedPerm K) (x : even K) :
    a * (carry a x).val = x.val * a := by
  change a * (a⁻¹*x.val*a) = _
  rw [← mul_assoc,mul_inv_cancel_left]

omit [FiniteDimensional ℂ V] in
theorem carry_trace (σ : Representation ℂ (SignedPerm K) V) (a : SignedPerm K) (x : even K) :
    σ.character (carry a x).val = σ.character x.val := by
  change σ.character (a⁻¹ * x.val * a) = _
  simpa only [inv_inv] using char_conj σ x.val a⁻¹

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem trace_switch (e : V ≃ₗ[ℂ] W) (f : End ℂ V) (g : End ℂ W)
    (h : ∀ x, e (f x) = g (e x)) : LinearMap.trace ℂ V f = LinearMap.trace ℂ W g := by
  rw [← LinearMap.trace_conj' f e]
  congr 1
  exact LinearMap.ext fun y ↦ (h (e.symm y)).trans (congrArg g (e.apply_symm_apply y))

variable {ρ : Representation ℂ (Perm I) V} (M : Metric ρ) {a : SignedPerm (Doubled I)}

theorem switched_plus (ha : parity a = -1) (x : even (Doubled I)) :
    (piece M 1).character (carry a x) = (piece M (-1)).character x := by
  exact trace_switch (V := ↥(M.part 1)) (W := ↥(M.part (-1))) (M.switch ha)
    (M.summand 1 (carry a x)) (M.summand (-1) x)
    (M.switch_action ha _ _ (by rw [carry_mul,mul_inv_cancel_right]))

theorem switched_minus (ha : parity a = -1) (x : even (Doubled I)) :
    (piece M (-1)).character (carry a x) = (piece M 1).character x := by
  have hi : parity a⁻¹ = -1 := (Wreath.parity_inv a).trans ha
  exact (trace_switch (V := ↥(M.part 1)) (W := ↥(M.part (-1))) (M.switch hi)
    (M.summand 1 x) (M.summand (-1) (carry a x))
    (M.switch_action hi _ _ (by rw [inv_inv]; rfl))).symm

theorem switched_sum (ha : parity a = -1) (x : even (Doubled I))
    (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (piece M s).character x + (piece M s).character (carry a x) =
      (frames ρ ρ).character x.val := by
  rw [sum_summands M]
  rcases hs with rfl|rfl
  · rw [switched_plus M ha]
  · rw [switched_minus M ha,add_comm]

end BMSZ.Counting.Wreath
