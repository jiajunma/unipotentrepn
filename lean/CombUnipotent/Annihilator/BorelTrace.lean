import CombUnipotent.Annihilator.BorelEigenline
import CombUnipotent.Annihilator.BorelExtension
import CombUnipotent.Annihilator.Eigenfunctional

/-!
# Orthogonality to the derived algebra of a maximal solvable subalgebra

An eigenline in the quotient would give a larger solvable subalgebra.
The resulting pairing with the Borel detects the weight opposite to
any weight vector outside it, even in the presence of a centre.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  (b : LieSubalgebra ℂ L) [LieAlgebra.IsSolvable b]
  (maximal : ∀ c : LieSubalgebra ℂ L, LieAlgebra.IsSolvable c → b ≤ c → c ≤ b)

include maximal in
theorem mem_of_borel_trace {x : L} (hx : ∀ y z : b, killingForm ℂ L x ⁅y.val,z.val⁆ = 0) :
    x ∈ b := by
  let U : LieSubmodule ℂ b L := {
    carrier := {u | ∀ y z : b, killingForm ℂ L u ⁅y.val,z.val⁆ = 0}
    zero_mem' := by intro y z; simp
    add_mem' := by
      intro u v hu hv y z
      rw [map_add, LinearMap.add_apply, hu y z, hv y z, zero_add]
    smul_mem' := by
      intro a u hu y z
      rw [map_smul, LinearMap.smul_apply, hu y z, smul_zero]
    lie_mem := by
      intro v u hu y z
      change LieModule.traceForm ℂ L L ⁅v.val,u⁆ ⁅y.val,z.val⁆ = 0
      rw [LieModule.traceForm_apply_lie_apply', leibniz_lie, map_add]
      change -(killingForm ℂ L u ⁅⁅v,y⁆.val,z.val⁆ +
        killingForm ℂ L u ⁅y.val,⁅v,z⁆.val⁆) = 0
      rw [hu, hu, add_zero, neg_zero] }
  by_contra hn
  obtain ⟨w, hw, hwb, hline⟩ := eigenline_mod_borel b U ⟨x, hx, hn⟩
  obtain ⟨c, hc, hbc, hwc⟩ := solvable_extension b w hw hline
  exact hwb (maximal c hc hbc hwc)

include maximal in
theorem opposite_weight (a : LieSubalgebra ℂ L) [LieRing.IsNilpotent a] (ha : a ≤ b)
    (χ : a → ℂ) {x : L} (hx : x ∉ b) (hw : ∀ y : a, ⁅y.val,x⁆ = χ y • x) :
    ∃ v ∈ b, v ≠ 0 ∧ ∀ y : a, ⁅y.val,v⁆ = -χ y • v := by
  let U : LieSubmodule ℂ a L := {
    toSubmodule := b.toSubmodule
    lie_mem := fun {y _} h ↦ b.lie_mem' (ha y.property) h }
  let φ : U →ₗ[ℂ] ℂ := (killingForm ℂ L x).comp U.toSubmodule.subtype
  have hφ : φ ≠ 0 := by
    intro h
    apply hx
    apply mem_of_borel_trace b maximal
    intro y z
    exact DFunLike.congr_fun h (⟨⁅y.val,z.val⁆, b.lie_mem' y.property z.property⟩ : U)
  have hact (y : a) (v : U) : φ ⁅y,v⁆ = -χ y * φ v := by
    have hu := LieModule.traceForm_apply_lie_apply' ℂ L L y.val x v.val
    rw [hw, map_smul, LinearMap.smul_apply, smul_eq_mul] at hu
    change LieModule.traceForm ℂ L L x ⁅y.val,v.val⁆ =
      -χ y * LieModule.traceForm ℂ L L x v.val
    rw [neg_mul, hu, neg_neg]
  obtain ⟨v, hv, he⟩ := weight_of_eigenfunctional a U φ (fun y ↦ -χ y) hφ hact
  exact ⟨v.val, v.property, fun h ↦ hv (Subtype.ext h), fun y ↦ congrArg Subtype.val (he y)⟩

end BMSZ.Counting.Continuation.AV
