import CombUnipotent.Cayley.SymPowerAction

/-! # The real structure on the symmetric power -/

noncomputable section

namespace BMSZ.Cayley.St.Binary
open Module LinearMap Module.End Complex MvPolynomial
open scoped Classical ComplexConjugate

variable {n : ℕ}

abbrev RealForms (n : ℕ) := homogeneousSubmodule (Fin 2) ℝ n

def extendReal (p : RealForms n) : Forms n :=
  ⟨MvPolynomial.map ofRealHom p.val,
    (mem_homogeneousSubmodule _ _).mpr
      (((mem_homogeneousSubmodule _ _).mp p.prop).map _)⟩

def conjugate (p : Forms n) : Forms n :=
  ⟨MvPolynomial.map (starRingEnd ℂ) p.val,
    (mem_homogeneousSubmodule _ _).mpr
      (((mem_homogeneousSubmodule _ _).mp p.prop).map _)⟩

theorem conjugate_coeff (p : Forms n) (d : Fin 2 →₀ ℕ) :
    (conjugate p).val.coeff d = conj (p.val.coeff d) := coeff_map _ _ _

/-- The real form in Construction §9.1 is exactly the fixed set of coefficient conjugation. -/
theorem fixed_iff (p : Forms n) :
    conjugate p = p ↔ ∃ q : RealForms n, extendReal q = p := by
  constructor
  · intro h
    have hp : p.val ∈ Set.range (MvPolynomial.map ofRealHom) := by
      apply mem_range_map_iff_coeffs_subset.mpr
      intro z hz
      obtain ⟨d,_,rfl⟩ := mem_coeffs_iff.mp hz
      refine ⟨(p.val.coeff d).re,conj_eq_iff_re.mp ?_⟩
      rw [← conjugate_coeff,h]
    obtain ⟨q,hq⟩ := hp
    refine ⟨⟨q,(mem_homogeneousSubmodule _ _).mpr
      (IsHomogeneous.of_map (f := ofRealHom) ofReal_injective ?_)⟩,Subtype.ext hq⟩
    rw [hq]
    exact (mem_homogeneousSubmodule _ _).mp p.prop
  · rintro ⟨q,rfl⟩
    apply Subtype.ext
    apply MvPolynomial.ext
    intro d
    rw [conjugate_coeff]
    change conj ((MvPolynomial.map ofRealHom q.val).coeff d) = _
    rw [coeff_map]
    exact Complex.conj_ofReal _

theorem real_structure (x : Std n) :
    identify n ((space n).J x) = conjugate (identify n x) := by
  have he (v : Std n) : read n (identify n v) = v := (identify n).symm_apply_apply v
  apply read_injective
  rw [he]
  ext j
  change (space n).J x j = _ * (conjugate (identify n x)).val.coeff _
  rw [real_apply,conjugate_coeff,identify_coeff]
  have h : (j.val.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [map_mul,map_inv₀,map_natCast,mul_inv_cancel_left₀ h]

theorem real_form (x : Std n) :
    (space n).J x = x ↔ ∃ q : RealForms n, extendReal q = identify n x := by
  rw [← (identify n).injective.eq_iff,real_structure,fixed_iff]

theorem conjugate_action (A : Mat) (p : Forms n) :
    conjugate (action n A p) = action n (A.map conj) (conjugate p) := by
  apply Subtype.ext
  change MvPolynomial.map conj (substitution A p.val) =
    substitution (A.map conj) (MvPolynomial.map conj p.val)
  induction p.val using MvPolynomial.induction_on with
  | C a =>
    simp [substitution,algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X,substitution_X,substitution_X]
    simp only [column,smul_eq_C_mul,map_add,map_mul,map_C,map_X,Matrix.map_apply]

theorem real_action (A : Matrix (Fin 2) (Fin 2) ℝ) (p : RealForms n) :
    ∃ q : RealForms n, extendReal q = action n (A.map ofReal) (extendReal p) := by
  have hA : (A.map ofReal).map conj = A.map ofReal := by
    ext i j
    simp
  exact (fixed_iff _).mp (by rw [conjugate_action,hA,(fixed_iff _).mpr ⟨p,rfl⟩])

end BMSZ.Cayley.St.Binary
