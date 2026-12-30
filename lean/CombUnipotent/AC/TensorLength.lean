import CombUnipotent.AC.TensorEquiv

/-! # Reversing a PBW word costs at most twice its length -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra Counting.Continuation
open scoped Classical TensorProduct
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {W : Type} [Ring W] [Algebra ℂ W]
  {L : Type} [LieRing L] [LieAlgebra ℂ L] {B : Type} [Ring B] [Algebra ℂ B]
  (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] W)

  [FiniteDimensional ℂ L]
  (F : ℕ → Submodule ℂ W)

/-- The antipode preserves the actual PBW piece, before passing to any quotient. -/
theorem antipode_first {u : UniversalEnvelopingAlgebra ℂ L} (hu : u ∈ (AV.enveloping L).filt.V) :
    antipode L u ∈ (AV.enveloping L).filt.V := by
  rw [(AV.enveloping L).span] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨x,rfl⟩
    · rw [antipode_one]
      exact Submodule.one_le.mp (AV.enveloping L).filt.unit
    change antipode L (ι ℂ x) ∈ _
    rw [antipode_letter]
    exact Submodule.neg_mem _ ((AV.enveloping L).gen x).prop
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

variable (unit : 1 ≤ F 0) (mono : Monotone F)
  (mul : ∀ i j, F i * F j ≤ F (i+j))
  (hρ : ∀ z : L, ρ (ι ℂ z) ∈ F 2)

include unit mono hρ in
theorem quadratic_first {u : UniversalEnvelopingAlgebra ℂ L}
    (hu : u ∈ (AV.enveloping L).filt.V) : ρ u ∈ F 2 := by
  rw [(AV.enveloping L).span] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨x,rfl⟩
    · rw [map_one]
      exact mono (Nat.zero_le _) (Submodule.one_le.mp unit)
    exact hρ x
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

include unit mono mul hρ in
theorem quadratic_word (j : ℕ) {u : UniversalEnvelopingAlgebra ℂ L}
    (hu : u ∈ (AV.enveloping L).filt.V^j) : ρ (antipode L u) ∈ F (2*j) := by
  induction j generalizing u with
  | zero =>
    rw [pow_zero] at hu
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hu
    rw [antipode_scalar,AlgHom.commutes,mul_zero]
    exact unit (Submodule.mem_one.mpr ⟨c,rfl⟩)
  | succ j ih =>
    rw [pow_succ'] at hu
    rw [Nat.mul_succ]
    refine Submodule.mul_induction_on
      (C := fun x ↦ ρ (antipode L x) ∈ F (2*j+2)) hu ?_ ?_
    · intro a ha b hb
      rw [antipode_mul,map_mul]
      exact mul _ _ (Submodule.mul_mem_mul (ih hb)
        (quadratic_first ρ F unit mono hρ (antipode_first ha)))
    · intro a b ha hb
      rw [map_add,map_add]
      exact Submodule.add_mem _ ha hb

end BMSZ.AC.IdealTransfer
