import CombUnipotent.Annihilator.AmbientTrace

/-!
# Adjoining a line to a solvable subalgebra

The eigenline modulo the subalgebra gives Lie closure. Alternation
and cyclic symmetry reduce the ambient criterion to the original
subalgebra and the one extra orthogonality condition.
-/

namespace BMSZ.Counting.Continuation.AV

open scoped Classical

theorem solvable_extension {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (b : LieSubalgebra ℂ L) [LieAlgebra.IsSolvable b]
    (x : L) (ho : ∀ y z : b, killingForm ℂ L x ⁅y.val,z.val⁆ = 0)
    (hx : ∀ y : b, ∃ a : ℂ, ⁅y.val,x⁆ - a • x ∈ b) :
    ∃ c : LieSubalgebra ℂ L, LieAlgebra.IsSolvable c ∧ b ≤ c ∧ x ∈ c := by
  let S : Submodule ℂ L :=
    { carrier := {u | ∃ y ∈ b, ∃ a : ℂ, u = y + a • x}
      zero_mem' := ⟨0, b.toSubmodule.zero_mem, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y, hy, a, rfl⟩ ⟨z, hz, d, rfl⟩
        exact ⟨y + z, b.toSubmodule.add_mem hy hz, a + d, by
          rw [add_smul, add_add_add_comm]⟩
      smul_mem' := by
        rintro d _ ⟨y, hy, a, rfl⟩
        exact ⟨d • y, b.toSubmodule.smul_mem d hy, d * a, by
          rw [smul_add, mul_smul]⟩ }
  have hb : ∀ y ∈ b, y ∈ S := fun y hy => ⟨y, hy, 0, by simp⟩
  have hxs : x ∈ S := ⟨0, b.toSubmodule.zero_mem, 1, by simp⟩
  have hbr : ∀ y ∈ b, ⁅y, x⁆ ∈ S := by
    intro y hy
    obtain ⟨a, ha⟩ := hx ⟨y, hy⟩
    exact ⟨⁅y, x⁆ - a • x, ha, a, (sub_add_cancel _ _).symm⟩
  let c : LieSubalgebra ℂ L :=
    { toSubmodule := S
      lie_mem' := by
        rintro _ _ ⟨y, hy, a, rfl⟩ ⟨z, hz, d, rfl⟩
        have hzx : ⁅x, z⁆ ∈ S := by
          rw [← lie_skew x z]
          exact S.neg_mem (hbr z hz)
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero]
        exact S.add_mem
          (S.add_mem (hb _ (b.lie_mem' hy hz)) (S.smul_mem a hzx))
          (S.smul_mem d (hbr y hy)) }
  refine ⟨c, (LieData.solvable_iff_killing c).mpr ?_, fun y hy => hb y hy, hxs⟩
  have cyc (u v w : L) :
      killingForm ℂ L u ⁅v, w⁆ = killingForm ℂ L w ⁅u, v⁆ := by
    exact (LieModule.traceForm_apply_lie_apply ℂ L L u v w).symm.trans
      (LieModule.traceForm_comm ℂ L L ⁅u, v⁆ w)
  have hxx (w : L) : killingForm ℂ L x ⁅x, w⁆ = 0 := by
    rw [cyc x x w, lie_self, map_zero]
  have hxw (w : L) : killingForm ℂ L x ⁅w, x⁆ = 0 := by
    rw [cyc x w x, hxx]
  have hfirst : ∀ v ∈ S, ∀ w ∈ S, killingForm ℂ L x ⁅v, w⁆ = 0 := by
    rintro _ ⟨v, hv, a, rfl⟩ _ ⟨w, hw, d, rfl⟩
    have hvw : killingForm ℂ L x ⁅v, w⁆ = 0 := ho ⟨v, hv⟩ ⟨w, hw⟩
    simp only [add_lie, lie_add, smul_lie, lie_smul, map_add, map_smul,
      hvw, hxx, hxw, smul_zero, add_zero]
  have hbase : ∀ u ∈ S, ∀ v ∈ b, ∀ w ∈ b, killingForm ℂ L u ⁅v, w⁆ = 0 := by
    rintro _ ⟨u, hu, a, rfl⟩ v hv w hw
    have huv : killingForm ℂ L u ⁅v, w⁆ = 0 :=
      (LieData.solvable_iff_killing b).mp inferInstance ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
    have hvw : killingForm ℂ L x ⁅v, w⁆ = 0 := ho ⟨v, hv⟩ ⟨w, hw⟩
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      huv, hvw, smul_zero, add_zero]
  have hmid : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ b, killingForm ℂ L u ⁅v, w⁆ = 0 := by
    rintro u hu _ ⟨v, hv, a, rfl⟩ w hw
    have hux : killingForm ℂ L u ⁅x, w⁆ = 0 := by
      rw [cyc u x w, cyc w u x]
      exact hfirst w (hb w hw) u hu
    rw [add_lie, smul_lie, map_add, map_smul, hbase u hu v hv w hw, hux,
      smul_zero, add_zero]
  intro u v w
  have hall : ∀ z ∈ S, killingForm ℂ L u.val ⁅v.val, z⁆ = 0 := by
    rintro _ ⟨z, hz, a, rfl⟩
    have huv : killingForm ℂ L u.val ⁅v.val, x⁆ = 0 := by
      rw [cyc u.val v.val x]
      exact hfirst u.val u.property v.val v.property
    rw [lie_add, lie_smul, map_add, map_smul,
      hmid u.val u.property v.val v.property z hz, huv, smul_zero, add_zero]
  exact hall w.val w.property

end BMSZ.Counting.Continuation.AV
