import CombUnipotent.Unitary.Saturation
import CombUnipotent.Orbit.InertiaMap

/-! # Hermitian power forms for elements of i times the unitary Lie algebra -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

open Module LinearMap
open scoped ComplexConjugate
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

/-- Use the self-adjoint representative, so the primitive form at
length n+1 is H(T^n x,y) for all n. -/
structure Adjoint (Q : Hermitian V) (T : Module.End ℂ V) : Prop where
  nonsingular : ∀ x, (∀ y, Q.B x y = 0) → x = 0
  adj (x y : V) : Q.B (T x) y = Q.B x (T y)

namespace Adjoint
variable (h : Adjoint Q T)
include h in
theorem pow_adj (n : ℕ) (x y : V) : Q.B ((T^n) x) y = Q.B x ((T^n) y) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp,comp_apply,h.adj,ih,
      ← mul_apply_eq_comp,← pow_succ,← Module.End.mul_eq_comp,← pow_succ']

def form (n : ℕ) : Hermitian V where
  B x y := Q.B ((T^n) x) y
  add x y z := by rw [map_add,Q.add]
  smul a x y := by rw [map_smul,Q.smul]
  herm x y := by rw [Q.herm,h.pow_adj n y]

theorem form_apply (n : ℕ) (x y : V) : (h.form n).B x y = Q.B ((T^n) x) y := rfl

theorem shift (i j : ℕ) (x y : V) :
    (h.form (2*i+j)).B x y = (h.form j).B ((T^i) x) ((T^i) y) := by
  rw [form_apply,form_apply,← h.pow_adj i,← mul_apply_eq_comp,← pow_add,
    ← mul_apply_eq_comp,← pow_add,show 2*i+j = (i+j)+i by omega]

theorem rad_top (n : ℕ) : (h.form n).rad ⊤ = ker (T^n) := by
  ext x
  rw [Hermitian.rad,Submodule.mem_inf,mem_ker]
  exact ⟨fun hx ↦ h.nonsingular _ fun y ↦ hx.2 y trivial,
    fun he ↦ ⟨trivial,fun y _ ↦ by rw [form_apply,he,Q.zero_left]⟩⟩

theorem stable (n : ℕ) : ker (T^(n+1)) ≤ (h.form n).perp (range T) := by
  intro x hx y hy
  obtain ⟨v,rfl⟩ := hy
  rw [form_apply,← h.adj,← mul_apply_eq_comp,← pow_succ',mem_ker.mp hx,Q.zero_left]

variable [FiniteDimensional ℂ V]
include h in
theorem orthogonal {P A : Submodule ℂ V} (ho : P ≤ Q.perp A) :
    finrank ℂ P + finrank ℂ A ≤ finrank ℂ V := by
  have h₁ := Hermitian.orthogonal_bound 1 ho le_top le_top
  have h₂ := Hermitian.orthogonal_bound (-1) ho le_top le_top
  have h₃ := Hermitian.orthogonal_bound 1 (Hermitian.perp_comm.mp ho) le_top le_top
  have h₄ := Hermitian.orthogonal_bound (-1) (Hermitian.perp_comm.mp ho) le_top le_top
  have hr := Q.index_rank ⊤
  have hz : Q.rad ⊤ = ⊥ := by
    ext x
    rw [Submodule.mem_bot]
    exact ⟨fun hx ↦ h.nonsingular _ fun y ↦ hx.2 y trivial,
      fun he ↦ by rw [he]; exact Submodule.zero_mem _⟩
  rw [hz,finrank_bot,finrank_top] at hr
  simp only [finrank_top,neg_neg] at h₁ h₂ h₃ h₄
  have := Q.index_rank P
  have ha := Q.index_rank A
  omega

include h in
theorem perp_kernel (n : ℕ) : Q.perp (ker (T^n)) = range (T^n) := by
  have hl : range (T^n) ≤ Q.perp (ker (T^n)) := by
    rintro _ ⟨x,rfl⟩ y hy
    rw [h.pow_adj,mem_ker.mp hy,Q.zero_right]
  have hp := h.orthogonal (show Q.perp (ker (T^n)) ≤ Q.perp (ker (T^n)) from le_rfl)
  have := (T^n).finrank_range_add_finrank_ker
  exact (Submodule.eq_of_le_of_finrank_le hl (by omega)).symm

end Adjoint

end BMSZ.TypeA.Induction
