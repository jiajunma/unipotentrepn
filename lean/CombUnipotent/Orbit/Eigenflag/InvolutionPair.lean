import CombUnipotent.Classical.Trace
import Mathlib.LinearAlgebra.Pi

/-! # Splitting a complex vector space under a linear involution -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Split into two eigenspaces by taking the sum and difference with the image. -/
theorem involution_pair (F : Module.End ℂ V) (hf : Function.Involutive F) :
  ∃ r : V ≃ₗ[ℂ] (LinearMap.ker (F - LinearMap.id) × LinearMap.ker (F + LinearMap.id)),
        (∀ x, (r (F x)).1 = (r x).1) ∧ (∀ x, (r (F x)).2 = -(r x).2) := by
  let P := LinearMap.ker (F - LinearMap.id)
  let N := LinearMap.ker (F + LinearMap.id)
  let A : Module.End ℂ V := LinearMap.id + F
  let B : Module.End ℂ V := LinearMap.id - F
  have ha : ∀ x : V, A x ∈ P := by
    intro x
    change A x ∈ LinearMap.ker (F - LinearMap.id)
    rw [LinearMap.mem_ker]
    change F (x + F x) - (x + F x) = 0
    rw [map_add, hf x]
    abel
  have hb : ∀ x : V, B x ∈ N := by
    intro x
    change B x ∈ LinearMap.ker (F + LinearMap.id)
    rw [LinearMap.mem_ker]
    change F (x - F x) + (x - F x) = 0
    rw [map_sub, hf x]
    abel
  let a : V →ₗ[ℂ] P := A.codRestrict P ha
  let b : V →ₗ[ℂ] N := B.codRestrict N hb
  let r0 : V →ₗ[ℂ] (P × N) := a.prod b
  let j : P × N → V := fun yz => (2 : ℂ)⁻¹ • (yz.1.val + yz.2.val)
  have hleft : Function.LeftInverse j r0 := by
    intro x
    change (2 : ℂ)⁻¹ • ((x + F x) + (x - F x)) = x
    have hsum : (x + F x) + (x - F x) = x + x := by abel
    rw [hsum, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have hright : Function.RightInverse j r0 := by
    intro yz
    have hy : F yz.1.val = yz.1.val := by
      have hy' := yz.1.property
      change yz.1.val ∈ LinearMap.ker (F - LinearMap.id) at hy'
      rw [LinearMap.mem_ker] at hy'
      change F yz.1.val - yz.1.val = 0 at hy'
      exact sub_eq_zero.mp hy'
    have hz : F yz.2.val = -yz.2.val := by
      have hz' := yz.2.property
      change yz.2.val ∈ LinearMap.ker (F + LinearMap.id) at hz'
      rw [LinearMap.mem_ker] at hz'
      change F yz.2.val + yz.2.val = 0 at hz'
      calc
        F yz.2.val = (F yz.2.val + yz.2.val) - yz.2.val := by abel
        _ = 0 - yz.2.val := by rw [hz']
        _ = -yz.2.val := by simp
    apply Prod.ext
    · apply Subtype.ext
      change (2 : ℂ)⁻¹ • (yz.1.val + yz.2.val) +
        F ((2 : ℂ)⁻¹ • (yz.1.val + yz.2.val)) = yz.1.val
      rw [map_smul, map_add, hy, hz, ← smul_add]
      have hinner : (yz.1.val + yz.2.val) + (yz.1.val + -yz.2.val) =
          yz.1.val + yz.1.val := by abel
      rw [hinner, ← two_smul ℂ,
        inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
    · apply Subtype.ext
      change (2 : ℂ)⁻¹ • (yz.1.val + yz.2.val) -
        F ((2 : ℂ)⁻¹ • (yz.1.val + yz.2.val)) = yz.2.val
      rw [map_smul, map_add, hy, hz, ← smul_sub]
      have hinner : (yz.1.val + yz.2.val) - (yz.1.val + -yz.2.val) =
          yz.2.val + yz.2.val := by abel
      rw [hinner, ← two_smul ℂ,
        inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have hr0 : Function.Bijective r0 := ⟨hleft.injective, hright.surjective⟩
  let r : V ≃ₗ[ℂ] (P × N) := LinearEquiv.ofBijective r0 hr0
  refine ⟨r, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change F x + F (F x) = x + F x
    rw [hf x]
    abel
  · intro x
    apply Subtype.ext
    change F x - F (F x) = -(x - F x)
    rw [hf x]
    abel

end BMSZ.Orbit.Eigenflag
