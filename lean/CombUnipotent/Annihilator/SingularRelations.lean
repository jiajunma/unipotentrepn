import CombUnipotent.Annihilator.BorelSpan
import CombUnipotent.Annihilator.CartanWeights

/-! # The full Verma relations for a singular vector
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem singular_relations {M : Fibre D.U} {μ : B.Weight} {v : M.V}
    (hw : v ∈ B.spaceAt M μ)
    (he : ∀ (a : R.positive) (e : D.L), B.HasRoot a.val e → M.d (D.gen e) v = 0) :
    R.relations (μ + R.rho) ≤ PBW.relations M v := by
  let W := ((PBW.relations M v).restrictScalars ℂ).comap (R.upper (μ + R.rho))
  have mem (e : B.b) : e ∈ W ↔ M.d (D.gen e.val) v = μ (B.pr e) • v := by
    change M.d (D.gen e.val - algebraMap ℂ D.U (((μ + R.rho) - R.rho) (B.pr e))) v = 0 ↔ _
    rw [add_sub_cancel_right, map_sub, LinearMap.sub_apply, M.d.commutes, sub_eq_zero]
    rfl
  have ht : W = ⊤ := by
    apply R.borel_span
    · intro H
      rw [mem, B.fixes]
      exact hw H
    · intro a e ha
      rw [mem, he a e.val ha, R.positive_projection a ha e.prop, map_zero, zero_smul]
  apply Submodule.span_le.mpr
  rintro _ ⟨e,rfl⟩
  exact (show e ∈ W from ht.ge Submodule.mem_top)

end BMSZ.Counting.Continuation.AV.Flag.Roots
