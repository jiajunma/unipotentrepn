import CombUnipotent.CountingProof.SimpleSummand
import CombUnipotent.CountingProof.CycleReversal
import Mathlib.LinearAlgebra.Trace

/-! # Lifting a symmetric coefficient from the point stabilizer -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv LinearMap Representation

variable {I J V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (Perm I) V} {σ : Representation ℂ (Perm J) W}
  {φ : Perm J →* Perm I}

namespace Summand
variable (S : Summand φ ρ σ)

def pr : Module.End ℂ V := S.i ∘ₗ S.p

theorem commute (u : Perm J) : S.pr * ρ (φ u) = ρ (φ u) * S.pr := by
  apply LinearMap.ext
  intro x
  change S.i (S.p (ρ (φ u) x)) = ρ (φ u) (S.i (S.p x))
  rw [S.proj,S.incl]

theorem compress (u : Perm J) : S.i ∘ₗ σ u ∘ₗ S.p = S.pr * ρ (φ u) := by
  apply LinearMap.ext
  intro x
  change S.i (σ u (S.p x)) = S.i (S.p (ρ (φ u) x))
  rw [S.proj]

variable (hr : ∀ g, ∃ h, φ h * g = g⁻¹ * φ h)
include hr

theorem trace_inv (g : Perm I) :
    trace ℂ V (S.pr * ρ g) = trace ℂ V (S.pr * ρ g⁻¹) := by
  obtain ⟨h,hh⟩ := hr g
  have ha : ρ (φ h) * ρ g = ρ g⁻¹ * ρ (φ h) := by rw [← map_mul,hh,map_mul]
  let u := φ h
  have hb : ρ u⁻¹ * ρ u = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  calc
    _ = trace ℂ V (ρ u⁻¹ * (ρ u * (S.pr * ρ g))) := by rw [← mul_assoc,hb,one_mul]
    _ = trace ℂ V ((S.pr * ρ g⁻¹ * ρ u) * ρ u⁻¹) := by
      rw [trace_mul_comm,← mul_assoc,← S.commute,mul_assoc S.pr (ρ (φ h)),ha,← mul_assoc S.pr]
    _ = _ := by rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

variable [FiniteDimensional ℂ W] [σ.IsIrreducible] (M : Metric σ)

theorem trace_adj (g : Perm I) (A : Module.End ℂ W) :
    trace ℂ V ((S.i ∘ₗ A ∘ₗ S.p) * ρ g) =
      trace ℂ V ((S.i ∘ₗ M.adj A ∘ₗ S.p) * ρ g⁻¹) := by
  induction A using end_induction σ with
  | h k =>
    have he : M.adj (σ k) = σ k⁻¹ := by
      apply M.ext
      intro x y
      rw [M.adj_eq,M.move,inv_inv]
    rw [he,compress,compress,mul_assoc,← map_mul,S.trace_inv hr,mul_inv_rev,
      ← map_inv φ,map_mul ρ,← mul_assoc,trace_mul_comm ℂ (_ * _),← mul_assoc,← S.commute]
  | ha A D hA hD =>
    simp only [map_add,add_comp,comp_add,add_mul,hA,hD]
  | hs a A ha =>
    simp only [map_smul,smul_comp,comp_smul,smul_mul_assoc,ha]

theorem coefficient_sym [FiniteDimensional ℂ V] (w : W) (g : Perm I) :
    M.B w (S.p (ρ g (S.i w))) = M.B w (S.p (ρ g⁻¹ (S.i w))) := by
  let A := (M.B w).smulRight w
  have he : M.adj A = A := by
    apply M.ext
    intro x y
    rw [M.adj_eq]
    unfold A
    rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,map_smul,map_smul,LinearMap.smul_apply,
      M.sym x w,smul_eq_mul,smul_eq_mul,mul_comm]
  have ht (k) : trace ℂ V ((S.i ∘ₗ A ∘ₗ S.p) * ρ k) = M.B w (S.p (ρ k (S.i w))) := by
    have hl : (S.i ∘ₗ A ∘ₗ S.p) * ρ k =
        (M.B w ∘ₗ S.p ∘ₗ ρ k).smulRight (S.i w) := by
      apply LinearMap.ext
      intro x
      simp only [A,mul_apply_eq_comp,comp_apply,LinearMap.smulRight_apply,map_smul]
    rw [hl,trace_smulRight]
    rfl
  rw [← ht,← ht,S.trace_adj hr M,he]

end Summand
end BMSZ.Counting.Paired
