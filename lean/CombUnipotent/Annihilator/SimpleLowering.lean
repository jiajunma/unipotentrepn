import CombUnipotent.Annihilator.SimpleSystem
import CombUnipotent.Annihilator.ReducedRoots
import CombUnipotent.Annihilator.RootNilpotent
import CombUnipotent.Annihilator.BorelSign
import CombUnipotent.Annihilator.VermaGenerator

/-! # Lowering a highest vector in a simple root direction
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Subtracting a simple root from a different positive root cannot
give a negative root. If the bracket is nonzero its root is again
different from the chosen one. -/
theorem bracket_off_simple (a : R.simples) (b : R.positive) (hne : b ≠ a.val)
    {x f : D.L} (hx : B.HasRoot b.val x) (hf : B.HasRoot (-a.val.val) f)
    (hn : ⁅x,f⁆ ≠ 0) :
    ∃ c : R.positive, c ≠ a.val ∧ B.HasRoot c.val ⁅x,f⁆ := by
  have hr : B.HasRoot (b.val - a.val.val) ⁅x,f⁆ := by
    refine ⟨hn, fun H ↦ ?_⟩
    rw [leibniz_lie, hx.2, hf.2, smul_lie, lie_smul, sub_eq_add_neg, LinearMap.add_apply,
      add_smul]
  have hd := sub_ne_zero.mpr (fun e ↦ hne (Subtype.ext e))
  rcases B.positive_or_neg_of_hasRoot hd hr with hp | hp
  · refine ⟨⟨_, (R.complete _).mpr hp⟩, ?_, hr⟩
    intro h
    have he : b.val - a.val.val = a.val.val := congrArg Subtype.val h
    exact R.no_double a.val ((sub_eq_iff_eq_add.mp he) ▸ b.prop : a.val.val + a.val.val ∈ R.positive)
  · let c : R.positive := ⟨_, (R.complete _).mpr hp⟩
    exfalso
    exact a.prop.2 ⟨c, b, ⟨0, by simp⟩, ⟨0, by simp⟩, by
      change a.val.val = -(b.val - a.val.val) + b.val
      rw [neg_sub, sub_add_cancel]⟩

/-- The projection from the Borel kills every positive root space. -/
theorem positive_projection (a : R.positive) {x : D.L} (hx : B.HasRoot a.val x)
    (hb : x ∈ B.b) : B.pr ⟨x, hb⟩ = 0 := by
  let h := R.coroot a.val
  let t : B.b := ⟨h.val, B.le h.prop⟩
  let e : B.b := ⟨x, hb⟩
  have he : ⁅t, e⁆ = (2 : ℂ) • e := Subtype.ext ((hx.2 h).trans (by rw [R.pair _ a.prop]; rfl))
  have hz := B.bracket t e
  rw [he, map_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

variable {M : Fibre D.U} {ν : B.Weight} {v : M.V}

theorem kills_highest (h : R.relations ν ≤ PBW.relations M v)
    (a : R.positive) {x : D.L} (hx : B.HasRoot a.val x) : M.d (D.gen x) v = 0 := by
  have hb := R.root_vector_mem a hx
  have e := R.generator_weight h ⟨x, hb⟩
  rw [R.positive_projection a hx hb, map_zero, zero_smul] at e
  exact e

theorem kills_off_simple (h : R.relations ν ≤ PBW.relations M v)
    (a : R.simples) {f : D.L} (hf : B.HasRoot (-a.val.val) f) (k : ℕ)
    (b : R.positive) (hne : b ≠ a.val) {x : D.L} (hx : B.HasRoot b.val x) :
    M.d (D.gen x) ((M.d (D.gen f) ^ k) v) = 0 := by
  induction k generalizing b x with
  | zero => simpa using R.kills_highest h b hx
  | succ k ih =>
    have he := sub_eq_iff_eq_add.mp (gen_commutator M x f).symm
    rw [pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp, he, LinearMap.add_apply, mul_apply_eq_comp,
      ih b hne hx, map_zero, add_zero]
    by_cases hn : ⁅x,f⁆ = 0
    · simp [hn]
    obtain ⟨c,hc,hr⟩ := R.bracket_off_simple a b hne hx hf hn
    exact ih c hc hr

end BMSZ.Counting.Continuation.AV.Flag.Roots
