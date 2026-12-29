import CombUnipotent.Orbit.Eigenflag.Velocity
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # Rank equations over the dual numbers -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

open TrivSqZeroExt

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {n : ℕ} {M N : V →ₗ[ℂ] W}

/-- Vanishing of every minor of order r+1 over the dual numbers.
Test in arbitrary source vectors and output covectors, so the
condition makes sense without choosing bases. -/
def minor_equations (M N : V →ₗ[ℂ] W) (r : ℕ) : Prop :=
  ∀ (p : W →ₗ[ℂ] (Fin (r+1) → ℂ)) (b : Fin (r+1) → V),
    (Matrix.of (fun i j ↦ ⟨p (M (b j)) i,p (N (b j)) i⟩) :
      Matrix (Fin (r+1)) (Fin (r+1)) (TrivSqZeroExt ℂ ℂ)).det = 0

/-- If the first column vanishes at order zero, its first
variation together with the remaining constant columns cannot
be the identity matrix when the determinant vanishes. -/
theorem det_one_velocity (X : Matrix (Fin (n+1)) (Fin (n+1)) (TrivSqZeroExt ℂ ℂ))
    (hz : ∀ i, (X i 0).fst = 0)
    (hs : ∀ i, (X i 0).snd = (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i 0)
    (ht : ∀ i j, (X i (Fin.succ j)).fst = (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) i j.succ) :
    X.det ≠ 0 := by
  let e : TrivSqZeroExt ℂ ℂ := ⟨0,1⟩
  let v : Fin (n+1) → TrivSqZeroExt ℂ ℂ := fun i ↦ ⟨(X i 0).snd,0⟩
  have he : X.updateCol 0 (e • v) = X := by
    ext i j : 1
    by_cases hj : j = 0
    · subst j
      rw [Matrix.updateCol_self,Pi.smul_apply,smul_eq_mul]
      apply TrivSqZeroExt.ext
      · rw [fst_mul,hz]; exact zero_mul _
      · rw [snd_mul]; simp [e,v]
    · rw [Matrix.updateCol_ne hj]
  let f := (fstHom ℂ ℂ ℂ).toRingHom
  have hid : f.mapMatrix (X.updateCol 0 v) = 1 := by
    ext i j
    change ((X.updateCol 0 v) i j).fst = _
    cases j using Fin.cases with
    | zero => rw [Matrix.updateCol_self]; exact hs i
    | succ j => rw [Matrix.updateCol_ne (Fin.succ_ne_zero j)]; exact ht i j
  have hf : (X.updateCol 0 v).det.fst = 1 := by
    change f _ = 1
    rw [RingHom.map_det,hid,Matrix.det_one]
  intro h
  rw [← he,Matrix.det_updateCol_smul] at h
  have h' := congrArg TrivSqZeroExt.snd h
  rw [snd_mul,hf] at h'
  simp [e] at h'

end BMSZ.Orbit.Eigenflag
