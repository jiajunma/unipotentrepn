import CombUnipotent.CountingProof.SymplecticGroup

/-! # Entrywise continuity on the symplectic group

For a map into the ordinary signed group there are no free phases.
The inverse matrix varies continuously by the adjugate formula. Thus
matrix entries suffice to test continuity in the topology inherited
from the group of units.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

variable {E : Type*} [TopologicalSpace E] {n : ℕ}

theorem units_cont {A : E → (Sq s)ˣ} (hA : Continuous fun t ↦ (A t).val) :
    Continuous A := by
  refine Units.continuous_iff.mpr ⟨hA, ?_⟩
  simp only [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hA.matrix_det.inv₀ fun t ↦ Matrix.GeneralLinearGroup.det_ne_zero (A t)).smul
    hA.matrix_adjugate

theorem plain_cont {f : E → group (balanced n)}
    (h : Continuous fun t ↦ projection _ (f t)) : Continuous f := by
  have hm : Continuous fun t ↦ (f t).val.1 := units_cont h
  have e : (fun t ↦ (f t).val.2) = fun _ ↦ (1 : ℂˣ) := by
    funext t
    exact Units.ext (phase_eq (f t))
  have hz : Continuous fun t ↦ (f t).val.2 := e.symm ▸ continuous_const
  exact (hm.prodMk hz).subtype_mk fun t ↦ (f t).property

theorem into_symp {f : E → symp n}
    (h : Continuous fun t ↦ projection _ (f t).val) : Continuous f :=
  (plain_cont h).subtype_mk fun t ↦ (f t).property

theorem symp_cont (n : ℕ) : Continuous fun g : symp n ↦ projection _ g.val :=
  (projection_cont _).comp continuous_subtypeVal

theorem symp_eval_cont (v : V (balanced n)) :
    Continuous fun g : symp n ↦ (sympEquiv n g).val v :=
  (symp_cont n).matrix_mulVec continuous_const

end BMSZ.Counting.Metaplectic
