import CombUnipotent.Cartans.RealFrameQReturn

/-! # The determinant condition on an actual quaternionic marked family -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open RealMatrix Standard Regular
open CartanB.Langlands.Chamber (Plane)
variable {t s r n : ℕ} {T K L B G : Type} [Group L]

open Lines QuaternionOrientation
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {a : T ≃ Fin t} {e : B ⊕ G ≃ Axis T (Fin s)} {o : I t s 0 ≃ Fin n}

namespace Marked
variable (x : Marked C (modelD a s) e o)

def preferred : Prop := Compatible x.place o (rename (pad a (Q.only s)) x.read)

theorem flag_vector (i : Y t s) :
    flag x.place o (rename (pad a (Q.only s)) x.read) (TypeDModel.slots o i) =
      (if (onLines (rename (pad a (Q.only s)) x.read) i).2 then (-1 : ℂ) else 1) •
        vector x.place x.param.chart i := by
  rw [← x.chart_read,chart_apply]
  simp only [flag,Function.comp_apply,Equiv.symm_apply_apply,polar,vector,map_mul,
    Perm.mul_apply]
  congr 3
  apply Subsingleton.elim

theorem preferred_iff [Fintype T] [FiniteDimensional ℂ V] :
    x.preferred ↔ parity x.read = 1 := by
  refine (QuaternionOrientation.compatible_iff x.place o (rename (pad a (Q.only s)) x.read)).trans ?_
  rw [parity_rename]

end Marked

end BMSZ.Counting.CartanQ.Langlands
