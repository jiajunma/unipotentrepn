import CombUnipotent.Annihilator.CorootUnique

/-! # Brackets of positive root spaces -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem root_vector_mem (a : R.positive) {x : D.L} (hx : B.HasRoot a.val x) : x ∈ B.b := by
  -- Positivity supplies a vector in the Borel on the same root line.
  obtain ⟨_, y, hb, hy⟩ := (R.complete _).mp a.prop
  obtain ⟨c, rfl⟩ := R.root_line a hy hx
  exact B.b.smul_mem c hb

theorem neg_not_positive (a : R.positive) : -a.val ∉ R.positive := by
  intro hn
  obtain ⟨e, f, he, hf, hef⟩ := R.root_pair _ a.prop
  let E : B.b := ⟨e, R.root_vector_mem a he⟩
  let F : B.b := ⟨f, R.root_vector_mem ⟨-a.val, hn⟩ hf⟩
  -- The projection kills the bracket and fixes the coroot.
  have hbr : ⁅E, F⁆ = (⟨(R.coroot a.val).val, B.le (R.coroot a.val).prop⟩ : B.b) :=
    Subtype.ext hef
  have hz := B.bracket E F
  rw [hbr, B.fixes] at hz
  have hp := R.pair _ a.prop
  rw [hz, map_zero] at hp
  norm_num at hp

theorem positive_add (a b : R.positive) (h : (b.val (R.coroot a.val)).re < 0) :
    a.val + b.val ∈ R.positive := by
  obtain ⟨e, f, he, _, t⟩ := R.triple a
  obtain ⟨x, _, hx, _, _⟩ := R.root_pair _ b.prop
  -- A primitive vector in the adjoint module has nonnegative integral weight.
  have hn : ⁅e, x⁆ ≠ 0 := by
    intro hz
    have p : t.HasPrimitiveVectorWith x (b.val (R.coroot a.val)) :=
      ⟨hx.1, hx.2 _, hz⟩
    obtain ⟨m, hm⟩ := p.exists_nat
    have hr := congrArg Complex.re hm
    simp only [Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb : ⁅e, x⁆ ∈ B.b :=
    B.b.lie_mem (R.root_vector_mem a he) (R.root_vector_mem b hx)
  have hr : B.HasRoot (a.val + b.val) ⁅e, x⁆ := by
    refine ⟨hn, fun H ↦ ?_⟩
    rw [leibniz_lie, he.2 H, hx.2 H, smul_lie, lie_smul, LinearMap.add_apply, add_smul]
  have hs : a.val + b.val ≠ 0 := by
    intro hz
    have heq : b.val = -a.val := eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hz)
    exact R.neg_not_positive a (heq ▸ b.prop : -a.val ∈ R.positive)
  exact (R.complete _).mpr ⟨hs, ⁅e, x⁆, hb, hr⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
