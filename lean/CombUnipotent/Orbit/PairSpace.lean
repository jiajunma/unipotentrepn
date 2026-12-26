import CombUnipotent.Orbit.SinglePair
import CombUnipotent.Orbit.LeviQuotient

/-! # A flag between consecutive levels of the kernel filtration -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {T : Module.End ℂ V} {P : Submodule ℂ V} {xs bs : DualPart}
  {o : Bool} {k i j : ℕ}

/-- The extra condition in the two dimensional gap says that the
chosen line is isotropic for the pairing at level j. -/
structure PairSpace (C : ClassicalSpace V) (T : Module.End ℂ V)
    (j : ℕ) (P : Submodule ℂ V) : Prop where
  lower : level T (j+1) ≤ P
  killed : P ≤ ker T
  lift : P ≤ (C.B.orthogonal P).map (T^j)

namespace PairSpace
variable (h : PairSpace C T j P) (ht : T ∈ C.g)
include h

theorem invariant (x) (hx : x ∈ P) : T x ∈ P := by rw [mem_ker.mp (h.killed hx)]; exact P.zero_mem

theorem upper : P ≤ level T j :=
  le_inf h.killed (h.lift.trans map_le_range)

include ht

theorem lift_le (hi : i ≤ j) : P ≤ (C.B.orthogonal P).map (T^i) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := h.lift hx
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hg : ∀ v ∈ C.B.orthogonal P, T v ∈ C.B.orthogonal P := stable_perp ht h.invariant
  refine ⟨(T^d) y,?_,by rw [pow_add,Module.End.mul_eq_comp,comp_apply]⟩
  clear h hi hx
  induction d with
  | zero => simpa
  | succ d ih =>
    rw [pow_succ',Module.End.mul_eq_comp,comp_apply]
    exact hg _ ih

theorem null : C.Null P := by
  have hh := h.lift_le ht (Nat.zero_le _)
  rw [pow_zero,show (1 : Module.End ℂ V) = LinearMap.id from rfl,Submodule.map_id] at hh
  exact fun _ hx _ hy ↦ hh hy _ hx

variable [FiniteDimensional ℂ V]

theorem early (hi : i ≤ j) :
    residualRank C T P i + 2 * finrank ℂ P = powerRank T i := by
  have hu : P ≤ range (T^i) := (h.upper.trans inf_le_right).trans (image_pow_le T hi)
  have he := modDim_inf ((C.B.orthogonal P).map (T^i)) P
  rw [inf_eq_right.mpr (h.lift_le ht hi),← range_mod ht] at he
  have hr := modDim_inf (range (T^i)) P
  rw [inf_eq_right.mpr hu] at hr
  unfold residualRank powerRank
  omega

omit ht in
theorem late_step (hi : j < i) {Q : Submodule ℂ V} (hq : Q ≤ range (T^i)) :
    modDim Q P = finrank ℂ (Q.map T) := by
  have h₁ : ker T ⊓ Q ≤ P :=
    (inf_le_inf_left _ (hq.trans (image_pow_le T hi))).trans h.lower
  have h₂ : P ≤ (ker T ⊓ P) ⊔ Q := le_sup_of_le_left (le_inf h.killed le_rfl)
  have h₃ : P.map T = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact mem_ker.mp (h.killed hv)
  have hh := modDim_exact h₁ h₂
  rwa [h₃,finrank_bot,add_zero] at hh

theorem late (hi : j < i) : residualRank C T P i = powerRank T (i+2) := by
  rw [residualRank,h.late_step hi map_le_range,← Submodule.map_comp,
    ← Module.End.mul_eq_comp,← pow_succ',← range_mod ht,
    h.late_step (by omega : j < i+1) le_rfl,← range_comp,← Module.End.mul_eq_comp,← pow_succ']
  rfl

omit ht [FiniteDimensional ℂ V] in
theorem block (hd : finrank ℂ P = k) : HasColumns (T.restrict h.invariant) [k] := by
  have hz : T.restrict h.invariant = 0 := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (mem_ker.mp (h.killed x.prop))
  rintro (_|n)
  · simp [hd]
  · rw [hz,powerRank,zero_pow (by omega : n+1 ≠ 0),range_zero,finrank_bot]
    simp

theorem flag (hp : Partition o xs) (hc : HasColumns T (glInduce o xs [k]))
    (hj : j = position xs k) (hd : finrank ℂ P = k) : Flag C T xs [k] P := by
  refine ⟨h.null ht,h.invariant,h.block hd,fun i ↦ ?_⟩
  subst j
  rcases le_or_gt i (position xs k) with hi|hi
  · have he := h.early ht hi
    rw [hd,hc] at he
    exact Nat.add_right_cancel (he.trans (pair_left hp hi))
  · rw [h.late ht hi,hc]
    exact pair_right hp hi.le

end PairSpace
end BMSZ.Orbit.Levi
