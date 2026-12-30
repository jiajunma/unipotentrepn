import CombUnipotent.LeviExtension.LaurentZpowRelation
import CombUnipotent.LeviExtension.LaurentShiftSingle

/-! # Full evaluation congruence and kernel inclusion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- Full evaluation congruence and kernel inclusion. -/
theorem laurent_shift_kernel (c : Ω) (hc : c ≠ 0) :
    let v := laurentSectionValue U c
    let T := laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))
    let R := LinearMap.range T
    let q := Submodule.mkQ R
    (∀ x : ℤ →₀ U, q x = q (Finsupp.single (0 : ℤ) (v x))) ∧
      LinearMap.ker v ≤ LinearMap.range T := by
  let v := laurentSectionValue U c
  let T := laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))
  let R := LinearMap.range T
  let q := Submodule.mkQ R
  change (∀ x : ℤ →₀ U, q x = q (Finsupp.single (0 : ℤ) (v x))) ∧
    LinearMap.ker v ≤ LinearMap.range T
  have hz : ∀ (i : ℤ) (u : U),
      q (Finsupp.single i u) =
        (c ^ i) • q (Finsupp.single (0 : ℤ) u) :=
    laurent_zpow_relation (Ω := Ω) (U := U) c hc
  have hv_single (i : ℤ) (u : U) :
      v (Finsupp.single i u) = c ^ i • u :=
    (laurent_shift_single (Ω := Ω) (U := U) c i u).2
  have h1 : ∀ x : ℤ →₀ U,
      q x = q (Finsupp.single (0 : ℤ) (v x)) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
        calc
          q (x + y) = q x + q y := map_add q x y
          _ = q (Finsupp.single (0 : ℤ) (v x)) +
              q (Finsupp.single (0 : ℤ) (v y)) := by rw [hx, hy]
          _ = q (Finsupp.single (0 : ℤ) (v x) +
              Finsupp.single (0 : ℤ) (v y)) := (map_add q _ _).symm
          _ = q (Finsupp.single (0 : ℤ) (v x + v y)) := by
            rw [← Finsupp.single_add]
          _ = q (Finsupp.single (0 : ℤ) (v (x + y))) := by
            rw [map_add v x y]
    | single i u =>
        calc
          q (Finsupp.single i u) =
              (c ^ i) • q (Finsupp.single (0 : ℤ) u) := hz i u
          _ = q ((c ^ i) • Finsupp.single (0 : ℤ) u) :=
            (map_smul q _ _).symm
          _ = q (Finsupp.single (0 : ℤ) (c ^ i • u)) := by
            rw [Finsupp.smul_single]
          _ = q (Finsupp.single (0 : ℤ) (v (Finsupp.single i u))) := by
            rw [hv_single i u]
  refine ⟨h1, ?_⟩
  intro x hx
  have hvx : v x = 0 := by
    simpa using hx
  have hqx : q x = 0 := by
    calc
      q x = q (Finsupp.single (0 : ℤ) (v x)) := h1 x
      _ = q 0 := by rw [hvx]; simp
      _ = 0 := map_zero q
  have hxker : x ∈ LinearMap.ker q := by
    simpa using hqx
  have hqker : LinearMap.ker q = R := by
    change LinearMap.ker (Submodule.mkQ R) = R
    exact Submodule.ker_mkQ R
  have hxR : x ∈ R := by
    rw [← hqker]
    exact hxker
  exact hxR

end BMSZ.Theory.LeviExtension.Effective
