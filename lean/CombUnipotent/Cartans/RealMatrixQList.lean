import CombUnipotent.Cartans.RealMatrixQCycle

/-! # The list of (6.5) read from actual quaternionic weight lines -/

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

def baseSlot : X t k → Bool
  | inl (_,b) => b
  | inr _ => false

def initial (x : X t k) := polar p (x,baseSlot x)

theorem j_initial (x : X t k) :
    C.J (initial p x) = multiplier (x,true) • polar p (cycle (x,true)) := by
  apply p.P.map.injective
  rw [initial,p.P.J,polar_map,map_smul p.P.map,polar_map]
  let D := (Chart.quatOrth t k).data
  change D.J _ = _
  rw [map_smulₛₗ,D.J_letter]
  rcases x with ⟨j,_|_⟩|((i|i)|i)
  all_goals try exact Fin.elim0 i
  all_goals
    norm_num [baseSlot,multiplier,cycle,D,Chart.quatOrth,Signs.model,Signs.qso,Signs.j,
      Signs.k,Signs.phase,Lines.bar,onLines_apply,realAction,complexPair,Lines.compact,
      turn,Roots.blocks,alternate,smul_smul]

variable (o : X t k ≃ Fin n)

def joint (o : X t k ≃ Fin n) := jointList C (initial p ∘ o.symm)

theorem joint_apply (i : X t k) (b : Bool) :
    joint p o (o i,b) = multiplier (i,b) • polar p (cycle (i,b)) := by
  cases b
  · simp only [joint,jointList,Function.comp_apply,Equiv.symm_apply_apply,multiplier,initial]
    rcases i with ⟨j,_|_⟩|v <;> rfl
  · simp only [joint,jointList,Function.comp_apply,Equiv.symm_apply_apply,j_initial]

end BMSZ.Counting.RealMatrix.QuaternionOrientation
