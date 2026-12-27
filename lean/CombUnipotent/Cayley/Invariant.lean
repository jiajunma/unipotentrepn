import CombUnipotent.Cayley.Monomial

/-! # All invariant forms on the standard module and the normalization in (9.1) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ}

theorem map_H {D : ClassicalSpace V} (t : Normal D) :
    t.hom Sl.H = t.H := by simp [Normal.hom_apply,Sl.H,Normal.act_mat]

theorem map_E {D : ClassicalSpace V} (t : Normal D) :
    t.hom Sl.E = t.E := by simp [Normal.hom_apply,Sl.E,Normal.act_mat]

theorem map_F {D : ClassicalSpace V} (t : Normal D) :
    t.hom Sl.F = t.F := by simp [Normal.hom_apply,Sl.F,Normal.act_mat]

theorem h_bin (i : Fin (n+1)) :
    (triple n).H (bin i) = (twice i : ℂ) • bin i := neutral_slot _ _

def Invariant (B : LinearMap.BilinForm ℂ (Std n)) : Prop :=
  ∀ a x y, B ((triple n).hom a x) y + B x ((triple n).hom a y) = 0

variable {B : LinearMap.BilinForm ℂ (Std n)} (h : Invariant B)
include h

theorem Invariant.off (i j : Fin (n+1)) (hne : i.rev ≠ j) : B (bin i) (bin j) = 0 := by
  have ht : twice i + twice j ≠ 0 := by
    intro he
    apply hne
    apply Fin.ext
    rw [Fin.val_rev]
    unfold twice at he
    omega
  have hz : (twice i : ℂ) + twice j ≠ 0 := by exact_mod_cast ht
  have hu := h Sl.H (bin i) (bin j)
  rw [map_H,h_bin,h_bin,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,
    ← add_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_left hz

theorem Invariant.step (i : Fin n) :
    B (bin i.succ) (bin i.succ.rev) = -B (bin i.castSucc) (bin i.castSucc.rev) := by
  have hu := h Sl.E (bin i.succ) (bin i.rev.succ)
  rw [map_E] at hu
  change B (shift n (bin i.succ)) _ + B _ (shift n (bin i.rev.succ)) = 0 at hu
  rw [shift_bin,shift_bin] at hu
  rw [Fin.rev_succ,Fin.rev_castSucc]
  exact eq_neg_of_add_eq_zero_right hu

/-- The first three conditions only determine the form up to a complex scalar. -/
theorem Invariant.scalar : ∃ z : ℂ, B = z • (space n).B := by
  let k : Fin (n+1) := 0
  let z := B (bin k) (bin k.rev) * weight k
  have he (i : Fin (n+1)) : B (bin i) (bin i.rev) = z * weight i := by
    induction i using Fin.induction with
    | zero =>
      change B (bin k) (bin k.rev) = _
      dsimp only [z]
      rw [mul_assoc,StringSpace.sq,mul_one]
    | succ i ih => rw [h.step,ih,StringSpace.step,mul_neg]
  refine ⟨z,LinearMap.BilinForm.ext_basis (Pi.basisFun ℂ (Fin (n+1))) ?_⟩
  intro i j
  simp only [Pi.basisFun_apply,← bin_eq,LinearMap.smul_apply,smul_eq_mul]
  rw [paired,bin_apply]
  by_cases h' : i.rev = j
  · subst j
    rw [he,ite_eq_left rfl,mul_one]
  · rw [h.off i j h',ite_eq_right h',mul_zero,mul_zero]

omit h in
theorem bin_ne (i : Fin (n+1)) : bin i ≠ 0 := by
  intro he
  have hi := congrFun he i
  simp [bin_apply] at hi

omit h in
theorem real_value (x : Std n) :
    (((space n).h x x).re : ℂ) = (space n).h x x :=
  Complex.conj_eq_iff_re.mp ((space n).h_conj x x)

/-- Imposing the fourth condition gives exactly the positive ray. -/
theorem Invariant.positive_iff :
    (∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ B ((space n).L x) ((space n).J x) = (r : ℂ)) ↔
      ∃ c : ℝ, 0 < c ∧ B = (c : ℂ) • (space n).B := by
  constructor
  · intro hp
    let u := bin (0 : Fin (n+1))
    obtain ⟨z,rfl⟩ := h.scalar
    obtain ⟨r,hr,he⟩ := hp u (bin_ne _)
    have hu := (space n).h_pos (bin_ne (0 : Fin (n+1)))
    change 0 < ((space n).h u u).re at hu
    change z * (space n).h u u = (r:ℂ) at he
    refine ⟨r / ((space n).h u u).re,div_pos hr hu,?_⟩
    have hz : z = ((r / ((space n).h u u).re : ℝ) : ℂ) := by
      rw [ofReal_div,eq_div_iff (ofReal_ne_zero.mpr hu.ne'),real_value]
      exact he
    rw [hz]
  · rintro ⟨c,hc,rfl⟩ x hx
    refine ⟨c * ((space n).h x x).re,mul_pos hc ((space n).h_pos hx),?_⟩
    rw [ofReal_mul,real_value]
    rfl

omit h in
/-- Multiplying the invariant form by i leaves the first three data unchanged
as conditions, but the diagonal of (9.1) ceases to be real. -/
theorem first_three (n : ℕ) :
    Invariant (I • (space n).B) ∧
    ∃ x, ((I • (space n).B) ((space n).L x) ((space n).J x)).im ≠ 0 := by
  constructor
  · intro a x y
    change I * _ + I * _ = _
    rw [← mul_add,invariant,mul_zero]
  · let u := bin (0 : Fin (n+1))
    refine ⟨u,?_⟩
    change (I * (space n).h u u).im ≠ 0
    rw [I_mul_im]
    exact ((space n).h_pos (bin_ne _)).ne'

end St

end BMSZ.Cayley
