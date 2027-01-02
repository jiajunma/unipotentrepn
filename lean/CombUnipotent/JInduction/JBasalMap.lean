import Mathlib.Algebra.MonoidAlgebra.Module
import CombUnipotent.JInduction.JActionBijection
import CombUnipotent.JInduction.JBasalSeparate
import CombUnipotent.JInduction.JBasalModel
import CombUnipotent.JInduction.JVermaModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent Flag.Roots Relation
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Verma coordinates preserve disjointness of the two summands. -/
theorem verma_cell_map (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [A : AV.RootAndCentre R] [AV.HighestCharacters Z] (u : R.weyl) :
    Disjoint
      (Submodule.map (vermaElement Z P c lam)
        (basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam) (Z.doubleCell P c lam u)))
      (Submodule.map (vermaElement Z P c lam) (Z.strictSpan P c lam u)) := by
  have hf : Function.Injective (vermaElement Z P c lam) :=
    (verma_element_bijective Z P c lam).1
  have hsets : Disjoint (Z.doubleCell P c lam u) (Z.strictCell P c lam u) := by
    apply Set.disjoint_left.mpr
    intro v hv
    exact verma_cell_separate Z P c lam u v hv
  have hAB : Disjoint
      (basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam) (Z.doubleCell P c lam u))
      (Z.strictSpan P c lam u) := by
    unfold basal strictSpan
    exact (Z.irreducible P c lam).linearIndependent.disjoint_span_image
      (s := Z.doubleCell P c lam u) (t := Z.strictCell P c lam u) hsets
  have hinf : (basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam) (Z.doubleCell P c lam u)) ⊓
      (Z.strictSpan P c lam u) = ⊥ := disjoint_iff.mp hAB
  rw [disjoint_iff]
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_inf] at hx
    rcases Submodule.mem_map.mp hx.1 with ⟨y1, hy1, hy1x⟩
    rcases Submodule.mem_map.mp hx.2 with ⟨y2, hy2, hy2x⟩
    have hy : y1 = y2 := hf (hy1x.trans hy2x.symm)
    have hy1B : y1 ∈ Z.strictSpan P c lam u := by
      rw [hy]
      exact hy2
    have hy1AB : y1 ∈ (basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam) (Z.doubleCell P c lam u)) ⊓
        (Z.strictSpan P c lam u) := by
      rw [Submodule.mem_inf]
      exact ⟨hy1, hy1B⟩
    rw [hinf] at hy1AB
    rw [Submodule.mem_bot] at hy1AB
    rw [Submodule.mem_bot, ← hy1x, hy1AB, map_zero]
  · exact bot_le

end BMSZ.Counting.Continuation.AV.Standards
