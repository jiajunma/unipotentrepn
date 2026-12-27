import CombUnipotent.Cartans.RealMatrixQList

/-! # Comparing the original top wedge with a hyperbolic flag, including the sign -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}

variable {t k : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} (p : Standard.Position C H (Chart.quatOrth t k))

open TypeDModel (slots)
variable (o : X t k ≃ Fin n)

def interleave (o : X t k ≃ Fin n) : Y t k ≃ Fin (2*n) :=
  (Equiv.prodCongr o (Equiv.refl _)).trans (adjacentOrder n)

def motion := reorder n * (interleave o).permCongr (rotate t k)

theorem motion_apply (x : Y t k) :
    motion o (interleave o x) = slots o (cycle x) := by
  rw [motion,Perm.mul_apply,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  exact reorder_apply _

theorem motion_sign : Perm.sign (motion o) = 1 := by
  rw [motion,map_mul,reorder_sign,one_mul,Perm.sign_permCongr,rotate_sign]

def flag (q : SignedPerm (X t k)) := polar p ∘ onLines q ∘ (slots o).symm

theorem flag_one (i : Y t k) : flag p o 1 (slots o i) = polar p i := by
  simp [flag]

theorem presentation :
    interlaced C (initial p ∘ o.symm) =
      fun i ↦ multiplier ((interleave o).symm i) • flag p o 1 (motion o i) := by
  funext i
  obtain ⟨⟨j,b⟩,rfl⟩ := (interleave o).surjective i
  rw [Equiv.symm_apply_apply,motion_apply,flag_one]
  change joint p o ((adjacentOrder n).symm (adjacentOrder n (o j,b))) = _
  rw [Equiv.symm_apply_apply,joint_apply]

theorem wedge (F : V [⋀^Fin (2*n)]→ₗ[ℂ] ℂ) :
    F (interlaced C (initial p ∘ o.symm)) = F (flag p o 1) := by
  rw [presentation]
  have h := F.map_smul_univ (fun i ↦ multiplier ((interleave o).symm i)) (flag p o 1 ∘ motion o)
  rw [(interleave o).symm.prod_comp,multiplier_prod,one_smul,F.map_perm,motion_sign] at h
  simpa only [Function.comp_def,Units.val_one,one_smul] using h

end BMSZ.Counting.RealMatrix.QuaternionOrientation
