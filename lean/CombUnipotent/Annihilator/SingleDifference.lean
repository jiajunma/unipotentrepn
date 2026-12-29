import CombUnipotent.Annihilator.CharacterFaithful

/-! # A single root difference determines a finite virtual character -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {I : Type} {Y : HighestLabels B I}


namespace Standards
variable (Z : Standards R Y)

include Z in
theorem character_upper (H : B.h) (he : ∀ a : R.positive, 1 ≤ (a.val H).re)
    (x : KGroup I) :
    ∃ b : ℝ, ∀ μ : B.Weight, b < (μ H).re → R.character Y x μ = 0 := by
  have hx := (irrBasis I).mem_span x
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    obtain ⟨ν,rfl⟩ := Z.label_surjective i
    refine ⟨(ν H).re,fun μ hm ↦ ?_⟩
    rw [R.character_simple]
    exact Z.vanishes_below H he ν μ hm.le (fun e ↦ hm.ne (by rw [e]))
  | zero => exact ⟨0,fun _ _ ↦ by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨b,hb⟩ := h
    obtain ⟨c,hc⟩ := k
    refine ⟨max b c,fun μ hm ↦ ?_⟩
    rw [map_add,Pi.add_apply,hb _ ((le_max_left _ _).trans_lt hm),
      hc _ ((le_max_right _ _).trans_lt hm),add_zero]
  | smul c _ _ h =>
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun μ hm ↦ by rw [map_smul,Pi.smul_apply,hb μ hm,smul_zero]⟩

include Z in
/-- Periodicity in a positive direction forces a virtual character to vanish. -/
theorem faithful_step (a : R.positive) :
    Function.Injective ((R.difference [a]).comp (R.character Y)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Z.faithful_character
  rw [map_zero]
  obtain ⟨H,he⟩ := R.positive_cartan
  obtain ⟨b,hb⟩ := Z.character_upper H he x
  have eq (μ : B.Weight) : R.character Y x μ = R.character Y x (μ + a.val) :=
    sub_eq_zero.mp (congrFun hx μ)
  funext μ
  have step (n : ℕ) : R.character Y x μ = R.character Y x (μ + n • a.val) := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,← add_assoc,← eq (μ+n • a.val),← ih]
  obtain ⟨n,hn⟩ := exists_nat_gt (b-(μ H).re)
  rw [step n]
  apply hb
  rw [LinearMap.add_apply,← Nat.cast_smul_eq_nsmul ℂ,LinearMap.smul_apply,
    smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero]
  linarith [mul_le_mul_of_nonneg_left (he a) (Nat.cast_nonneg (α := ℝ) n)]

end Standards
end BMSZ.Counting.Continuation.AV
