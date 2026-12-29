import CombUnipotent.Orbit.Eigenflag.MinorCriterion

/-! # Lifting all kernels of the first-order operator -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

/-- The coefficient of e in the indicated power of T + e A. -/
def power_variation (T A : Module.End ℂ V) : ℕ → Module.End ℂ V
  | 0 => 0
  | n+1 => A * T^n + T * power_variation T A n

/-- The first-order operator on a vector with its first variation. -/
def first_order (T A : Module.End ℂ V) : Module.End ℂ (V × V) :=
  (T ∘ₗ LinearMap.fst ℂ V V).prod
    (A ∘ₗ LinearMap.fst ℂ V V + T ∘ₗ LinearMap.snd ℂ V V)

omit [FiniteDimensional ℂ V] in
theorem first_order_pow (T A : Module.End ℂ V) (n : ℕ) (v w : V) :
    (first_order T A ^ n) (v,w) =
      ((T^n) v,power_variation T A n v + (T^n) w) := by
  induction n with
  | zero => simp [power_variation]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,power_variation,pow_succ']
    change (T ((T^n) v), A ((T^n) v) + T (power_variation T A n v + (T^n) w)) =
      (_,A ((T^n) v) + T (power_variation T A n v) + T ((T^n) w))
    rw [map_add,add_assoc,mul_apply_eq_comp]

/-- The ambient rank equations at a nilpotent matrix, with no
prior orbit or flag assumptions. -/
def rank_velocity (T A : Module.End ℂ V) : Prop :=
  ∀ n, minor_equations (T^n) (power_variation T A n) (powerRank T n)

theorem rank_velocity_iff :
    rank_velocity T A ↔ ∀ n v, (T^n) v = 0 →
      ∃ w, (first_order T A ^ n) (v,w) = 0 := by
  unfold rank_velocity powerRank
  simp only [minor_equations_iff,first_order_pow,Prod.mk_eq_zero]
  refine forall_congr' fun n ↦ forall_congr' fun v ↦ imp_congr_right fun h ↦ ?_
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨-u,h,by rw [map_neg,hu,add_neg_cancel]⟩
  · rintro ⟨u,_,hu⟩
    exact ⟨-u,by rw [map_neg,← eq_neg_iff_add_eq_zero.mpr hu]⟩

end BMSZ.Orbit.Eigenflag
