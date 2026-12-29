import CombUnipotent.Symmetric.MarkedPlaneColumns
import CombUnipotent.Symmetric.MarkedPlaneBounds
import CombUnipotent.Symmetric.MarkedPlaneLaws
import Mathlib.Algebra.Group.MinimalAxioms

/-! # The compact group of unit pairs in two complex coordinates -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open scoped ComplexConjugate

abbrev UnitBlock := {z : ℂ × ℂ // unitPair z.1 z.2}

def blockMul (p q : UnitBlock) : UnitBlock :=
  ⟨(p.val.1 * q.val.1 - p.val.2 * conj q.val.2, p.val.1 * q.val.2 + p.val.2 * conj q.val.1),
    unitPair_mul p.property q.property⟩

def blockInv (p : UnitBlock) : UnitBlock :=
  ⟨(conj p.val.1, -p.val.2), unitPair_inv p.property⟩

def blockOne : UnitBlock := ⟨(1, 0), by simp [unitPair]⟩

theorem block_assoc (p q r : UnitBlock) :
    blockMul (blockMul p q) r = blockMul p (blockMul q r) := by
  apply Subtype.ext
  apply Prod.ext <;> simp only [blockMul, map_mul, map_add, map_sub, starRingEnd_self_apply] <;> ring

theorem block_right_inv (p : UnitBlock) : blockMul p (blockInv p) = blockOne := by
  apply Subtype.ext
  apply Prod.ext
  · change p.val.1 * conj p.val.1 - p.val.2 * conj (-p.val.2) = 1
    rw [map_neg, mul_neg, sub_neg_eq_add]
    exact p.property
  · change p.val.1 * (-p.val.2) + p.val.2 * conj (conj p.val.1) = 0
    rw [starRingEnd_self_apply]
    ring

instance unitBlockGroup : Group UnitBlock :=
  letI : Mul UnitBlock := ⟨blockMul⟩
  letI : One UnitBlock := ⟨blockOne⟩
  letI : Inv UnitBlock := ⟨blockInv⟩
  Group.ofRightAxioms block_assoc (fun p ↦ by
    change blockMul p blockOne = p
    exact Subtype.ext (by simp [blockMul, blockOne])) block_right_inv

instance unitBlockTopology : IsTopologicalGroup UnitBlock where
  continuous_mul := by
    change Continuous (fun p : UnitBlock × UnitBlock ↦ blockMul p.1 p.2)
    unfold blockMul
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> fun_prop
  continuous_inv := by
    change Continuous blockInv
    unfold blockInv
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> fun_prop

theorem unitBlock_compact : IsCompact (Set.univ : Set UnitBlock) := by
  have h := compact_unitPair_of_bounds (fun _ _ ↦ unitPair_bounds)
  have : CompactSpace UnitBlock := isCompact_iff_compactSpace.mp h
  exact isCompact_univ

end BMSZ.Counting.Symmetric.Marked.Cartan
