import CombUnipotent.Cayley.SymPowerMetric

/-! # Reality and positivity in Construction (9.1) -/

noncomputable section

namespace BMSZ.Cayley.St.Binary
open Module LinearMap Module.End Complex MvPolynomial
open scoped Classical ComplexConjugate

variable {n : ℕ}

abbrev Pairing (n : ℕ) := LinearMap.BilinForm ℂ (Forms n)

/-- The candidate form (9.1) for an arbitrary choice of the invariant bilinear form. -/
def candidate (B : Pairing n) (p q : Forms n) : ℂ :=
  B ((metric n).L p) ((metric n).J q)

def Hermitian (B : Pairing n) : Prop :=
  ∀ p q, conj (candidate B p q) = candidate B q p

def RealPairing (B : Pairing n) : Prop :=
  ∀ p q, B (conjugate p) (conjugate q) = conj (B p q)

def Positive (B : Pairing n) : Prop :=
  Hermitian B ∧ ∀ p, p ≠ 0 → 0 < (candidate B p p).re

theorem candidate_scalar (c : ℂ) (p q : Forms n) :
    candidate (c • (metric n).B) p q = c * (metric n).h p q := rfl

theorem candidate_first (c : ℂ) :
    candidate (c • (metric n).B) (term 0) (term 0) = c * (n.factorial : ℂ) := by
  rw [candidate_scalar,metric_h_term]
  simp

theorem real_term (j : Fin (n+1)) : conjugate (term j) = term j := by
  rw [← identify_term,← real_structure,monomial_real]

theorem first_ne_zero (n : ℕ) : term (0 : Fin (n+1)) ≠ 0 := by
  intro h
  have he := candidate_first (n := n) 1
  rw [h] at he
  simp [candidate] at he
  exact Nat.factorial_ne_zero n (by exact_mod_cast he.symm)

variable {B : Pairing n} (h : IsInvariant B)
include h

theorem IsInvariant.scalar_of_first (he : (candidate B (term 0) (term 0)).im = 0) :
    ∃ r : ℝ, B = (r : ℂ) • (metric n).B := by
  obtain ⟨c,rfl⟩ := h.scalar
  rw [candidate_first,← conj_eq_iff_im,map_mul,map_natCast] at he
  have hc : conj c = c := mul_right_cancel₀
    (by exact_mod_cast Nat.factorial_ne_zero n) he
  exact ⟨c.re,by rw [Complex.conj_eq_iff_re.mp hc]⟩

theorem IsInvariant.hermitian_iff :
    Hermitian B ↔ ∃ r : ℝ, B = (r : ℂ) • (metric n).B := by
  constructor
  · intro hh
    exact h.scalar_of_first (conj_eq_iff_im.mp (hh _ _))
  · rintro ⟨r,rfl⟩ p q
    rw [candidate_scalar,candidate_scalar,map_mul,conj_ofReal,(metric n).h_conj]

theorem IsInvariant.hermitian_iff_first :
    Hermitian B ↔ (candidate B (term 0) (term 0)).im = 0 := by
  constructor
  · intro hh
    exact conj_eq_iff_im.mp (hh _ _)
  · exact fun he ↦ h.hermitian_iff.mpr (h.scalar_of_first he)

theorem IsInvariant.hermitian_iff_real :
    Hermitian B ↔ RealPairing B := by
  constructor
  · intro hh
    obtain ⟨r,rfl⟩ := h.hermitian_iff.mp hh
    intro p q
    change (r:ℂ) * (metric n).B _ _ = conj ((r:ℂ) * (metric n).B _ _)
    rw [map_mul,conj_ofReal,← metric_J,← metric_J,(metric n).B_J]
  · intro hr
    apply h.hermitian_iff_first.mpr
    apply conj_eq_iff_im.mp
    rw [candidate,← hr,← metric_J,← metric_J,(metric n).comm,
      metric_J (term 0),real_term,metric_J,real_term]

theorem IsInvariant.hermitian_iff_real_values :
    Hermitian B ↔ ∀ p q : RealForms n, (B (extendReal p) (extendReal q)).im = 0 := by
  constructor
  · intro hh p q
    apply conj_eq_iff_im.mp
    rw [← h.hermitian_iff_real.mp hh,(fixed_iff _).mpr ⟨p,rfl⟩,(fixed_iff _).mpr ⟨q,rfl⟩]
  · intro hr
    apply h.hermitian_iff_first.mpr
    obtain ⟨p,hp⟩ := (fixed_iff _).mp (real_term (0 : Fin (n+1)))
    have hu : conjugate ((metric n).L (term 0)) = (metric n).L (term 0) := by
      rw [← metric_J,(metric n).comm,metric_J,real_term]
    obtain ⟨q,hq⟩ := (fixed_iff _).mp hu
    rw [candidate,metric_J,real_term,← hq,← hp]
    exact hr _ _

theorem IsInvariant.positive_iff :
    Positive B ↔ ∃ r : ℝ, 0 < r ∧ B = (r : ℂ) • (metric n).B := by
  constructor
  · rintro ⟨hh,hp⟩
    obtain ⟨r,rfl⟩ := h.hermitian_iff.mp hh
    have he := hp (term 0) (first_ne_zero n)
    rw [candidate_first,mul_re,ofReal_re,natCast_re,ofReal_im,zero_mul,sub_zero] at he
    exact ⟨r,pos_of_mul_pos_left he (Nat.cast_nonneg _),rfl⟩
  · rintro ⟨r,hr,rfl⟩
    refine ⟨h.hermitian_iff.mpr ⟨r,rfl⟩,fun p hp ↦ ?_⟩
    rw [candidate_scalar,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact mul_pos hr ((metric n).h_pos hp)

theorem IsInvariant.positive_iff_first :
    Positive B ↔ (candidate B (term 0) (term 0)).im = 0 ∧
      0 < (candidate B (term 0) (term 0)).re := by
  constructor
  · rintro ⟨hh,hp⟩
    exact ⟨h.hermitian_iff_first.mp hh,hp _ (first_ne_zero n)⟩
  · rintro ⟨hi,hr⟩
    obtain ⟨r,rfl⟩ := h.scalar_of_first hi
    rw [candidate_first,mul_re,ofReal_re,natCast_re,ofReal_im,zero_mul,sub_zero] at hr
    exact h.positive_iff.mpr ⟨r,pos_of_mul_pos_left hr (Nat.cast_nonneg _),rfl⟩

omit h in
/-- Even nondegeneracy leaves the phase undetermined. Multiplication by i
preserves invariance and changes the value on X^n to i n!. -/
theorem phase_counterexample (n : ℕ) :
    IsInvariant (I • (metric n).B) ∧ (I • (metric n).B).Nondegenerate ∧
    candidate (I • (metric n).B) (term 0) (term 0) = I * (n.factorial : ℂ) ∧
    ¬ Hermitian (I • (metric n).B) := by
  have hinv : IsInvariant (I • (metric n).B) := by
    intro m p q
    change I * _ + I * _ = _
    rw [← mul_add,metric_invariant n m p q,mul_zero]
  refine ⟨hinv,?_,candidate_first _,?_⟩
  · constructor
    · intro p hp
      apply (metric n).nondegenerate.1 p
      intro q
      exact (mul_eq_zero.mp (show I * (metric n).B p q = 0 from hp q)).resolve_left I_ne_zero
    · intro q hq
      apply (metric n).nondegenerate.2 q
      intro p
      exact (mul_eq_zero.mp (show I * (metric n).B p q = 0 from hq p)).resolve_left I_ne_zero
  · rw [hinv.hermitian_iff_first,candidate_first,I_mul_im,natCast_re]
    exact_mod_cast Nat.factorial_ne_zero n

end BMSZ.Cayley.St.Binary
