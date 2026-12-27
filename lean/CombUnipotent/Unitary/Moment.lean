import CombUnipotent.Unitary.Antilinear

/-! # Full rank and the two Hermitian moment operators of a unitary tensor -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

variable {A : W →ₗ⋆[ℂ] V} {B : V →ₗ⋆[ℂ] W}

/-- The two contractions of the same tensor in V ⊗ W. -/
structure Moment (Q : Hermitian V) (R : Hermitian W)
    (A : W →ₗ⋆[ℂ] V) (B : V →ₗ⋆[ℂ] W)
    (T : Module.End ℂ V) (N : Module.End ℂ W) : Prop where
  adj (x y) : Q.B (A y) x = R.B (B x) y
  large (x) : T x = A (B x)
  small (y) : N y = B (A y)

namespace Moment
variable (h : Moment Q R A B T N)
include h

theorem top_adj (x y : V) : Q.B (T x) y = Q.B x (T y) := by
  rw [h.large,h.adj,← Q.herm (T y),h.large,h.adj,R.herm]

theorem source_adj (x y : W) : R.B (N x) y = R.B x (N y) := by
  rw [h.small,← h.adj,← R.herm (N y),h.small,← h.adj,Q.herm]

theorem shift (i : ℕ) (x : V) : (T^(i+1)) x = A ((N^i) (B x)) := by
  induction i with
  | zero => rw [pow_one,pow_zero,one_apply_eq_self,h.large]
  | succ i ih =>
    rw [pow_succ' T,mul_apply_eq_comp,ih,h.large,pow_succ' N,mul_apply_eq_comp,h.small]

theorem pairing (i : ℕ) (x y : V) : Q.B ((T^(i+1)) x) y = R.B (B y) ((N^i) (B x)) := by
  rw [h.shift,h.adj]

/-- Full column rank forces a surjection onto the smaller Hermitian space. -/
theorem surjective [FiniteDimensional ℂ W]
    (hd : finrank ℂ (range T) = finrank ℂ W) : Function.Surjective B := by
  let e := (Module.finBasis ℂ W).equivFun
  let c : W ≃ₗ⋆[ℂ] W := (e.trans (starLinearEquiv ℂ)).trans e.symm
  let f : V →ₗ[ℂ] W := c.toLinearMap.comp B
  let g : W →ₗ[ℂ] V := A.comp c.symm.toLinearMap
  have ht : T = g.comp f := by
    ext x
    change T x = A (c.symm (c (B x)))
    rw [h.large,c.symm_apply_apply]
  have hs : Function.Surjective f := by
    rw [← range_eq_top]
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,← hd,ht,range_comp]
    exact Submodule.finrank_map_le _ _
  intro w
  obtain ⟨x,hx⟩ := hs (c w)
  exact ⟨x,c.injective hx⟩

variable (X : Adjoint Q T) (Y : Adjoint R N)

theorem quadratic (j : ℕ) (x : V) :
    (X.form (j+1)).val x = (Y.form j).val (B x) := by
  rw [Hermitian.val,Hermitian.val,X.form_apply,Y.form_apply,h.pairing,Y.pow_adj]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem indices (hs : Function.Surjective B) (j : ℕ) : X.total (j+1) = Y.total j :=
  Prod.ext (pull_anti 1 B hs (h.quadratic X Y j)) (pull_anti (-1) B hs (h.quadratic X Y j))

variable {a : ℕ} {xs : DualPart}

omit [FiniteDimensional ℂ V] in
theorem onto (ht : HasColumns T (a::xs)) (hn : HasColumns N xs) : Function.Surjective B := by
  apply h.surjective
  have h₁ := ht 1
  have h₀ := hn 0
  simp [powerRank] at h₁
  rw [powerRank,pow_zero,show (1 : Module.End ℂ W) = LinearMap.id from rfl,
    range_id,finrank_top] at h₀
  exact h₁.trans h₀.symm

theorem descent (ht : HasColumns T (a::xs)) (hn : HasColumns N xs) :
    (X.read (a::xs).length).tail = Y.read xs.length := by
  apply powers_ext
  · rw [← SYD.tail_cols,X.shape ht,Y.shape hn]
    rfl
  intro j
  rw [← powers_succ,X.read_power ht.kill,Y.read_power hn.kill]
  exact h.indices X Y (h.onto ht hn) j

end Moment

end BMSZ.TypeA.Induction
