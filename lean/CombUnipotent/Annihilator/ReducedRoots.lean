import CombUnipotent.Annihilator.PositiveBracket

/-! # No multiple roots in the actual adjoint representation
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem no_triple (a : R.positive) :
    a.val + (a.val + a.val) ∉ R.positive := by
  intro h
  obtain ⟨m, hm⟩ := R.root_integer a ⟨_, h⟩
  have he := R.pair _ h
  rw [LinearMap.add_apply, LinearMap.add_apply, hm] at he
  have : m + (m + m) = 2 := by exact_mod_cast he
  omega

/-- A weight-four vector would have to lower into the raising line.
The next higher weight is excluded by Cartan integrality. -/
theorem no_double (a : R.positive) : a.val + a.val ∉ R.positive := by
  intro h
  obtain ⟨e, f, he, hf, hef⟩ := R.root_pair _ a.prop
  obtain ⟨x, _, hx, _, _⟩ := R.root_pair _ h
  have hex : ⁅e, x⁆ = 0 := by
    by_contra hn
    apply R.no_triple a
    apply (R.complete _).mpr
    have hne : a.val + (a.val + a.val) ≠ 0 := by
      intro hz
      have hu := LinearMap.congr_fun hz (R.coroot a.val)
      simp only [LinearMap.add_apply, R.pair _ a.prop, LinearMap.zero_apply] at hu
      norm_num at hu
    have hb := B.b.lie_mem (R.root_vector_mem a he) (R.root_vector_mem ⟨_, h⟩ hx)
    refine ⟨hne, ⁅e, x⁆, hb, hn, fun H ↦ ?_⟩
    rw [leibniz_lie, he.2 H, hx.2 H, smul_lie, lie_smul]
    simp only [LinearMap.add_apply, add_smul]
  have hefx : ⁅e, ⁅f,x⁆⁆ = 0 := by
    by_cases hz : ⁅f,x⁆ = 0
    · rw [hz, lie_zero]
    have hv : B.HasRoot a.val ⁅f,x⁆ := by
      refine ⟨hz, fun H ↦ ?_⟩
      rw [leibniz_lie, hf.2 H, hx.2 H, smul_lie, lie_smul, ← add_smul,
        LinearMap.neg_apply, LinearMap.add_apply, neg_add_cancel_left]
    obtain ⟨u, hu⟩ := R.root_line a he hv
    rw [hu, lie_smul, lie_self, smul_zero]
  rw [leibniz_lie, hef, hex, lie_zero, add_zero, hx.2, LinearMap.add_apply,
    R.pair _ a.prop] at hefx
  exact (smul_ne_zero (by norm_num : (2 : ℂ) + 2 ≠ 0) hx.1) hefx

end BMSZ.Counting.Continuation.AV.Flag.Roots
