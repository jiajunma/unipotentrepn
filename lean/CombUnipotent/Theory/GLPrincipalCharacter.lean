import CombUnipotent.Theory.GLPrincipalRoots

/-! # The actual complex character with split Cartan parameter (δ,ν) -/

noncomputable section

namespace BMSZ.Theory.GLPrincipal
open scoped Classical ComplexConjugate
open MeasureTheory

open GLUnitary (standard block signDet Piece realCharacter line)
open GoodUnitary (Slots)
open Matrix TypeA Orbit Counting.BlockSigns

variable {b : DualPart} {hb : b.SortedGE}

variable {I : Type}

theorem diagonal_mul (g h : upper b) (t : Slots b) :
    diagonal (g*h) t = diagonal g t * diagonal h t :=
  congrFun (Matrix.BlockTriangular.diag_mul Function.injective_id
    (g.property t.1) (h.property t.1)) t.2

theorem diagonal_continuous (t : Slots b) : Continuous (fun g : upper b ↦ diagonal g t) := by
  have h : Continuous (fun g : upper b ↦ (g.val t.1).val) :=
    Units.continuous_val.comp ((continuous_apply t.1).comp continuous_subtypeVal)
  exact h.matrix_elem t.2 t.2

/-- Value on a single nonzero split coordinate. -/
def term (x : Param I) (i : I) (a : ℝ) : ℂ :=
  (if x.δ i then sgn a else 1) * ((|a| : ℝ) : ℂ) ^ x.ν i

theorem term_mul (x : Param I) (i : I) (a c : ℝ) :
    term x i (a*c) = term x i a * term x i c := by
  have he : sgn (a*c) = sgn a * sgn c := by
    rw [sgn,sgn,sgn,abs_mul,mul_div_mul_comm,Complex.ofReal_mul]
  unfold term
  rw [he,abs_mul,Complex.ofReal_mul,
    Complex.ofReal_mul_cpow (abs_nonneg _)]
  cases x.δ i <;> simp [mul_mul_mul_comm]

theorem term_eq (x : Param I) (i : I) (a : ℝ) :
    term x i a = (if x.δ i then sgn a else 1) *
      ((|a| ^ ((x.twice i : ℝ) / 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow (abs_nonneg _)]
  simp [term,Param.ν]

/-- Inflation from the split torus of the product to the product Borel. -/
def character (x : Param I) (e : Slots b ≃ I) : upper b →* ℂ where
  toFun g := ∏ i : Slots b, term x (e i) (diagonal g i)
  map_one' := by
    apply Finset.prod_eq_one
    intro i _
    have h : diagonal (1 : upper b) i = 1 := Matrix.one_apply_eq _
    rw [h]
    simp [term,sgn]
  map_mul' g h := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [diagonal_mul,term_mul]

theorem character_continuous (x : Param I) (e : Slots b ≃ I) : Continuous (character x e) := by
  refine continuous_finsetProd (f := fun (i : Slots b) (g : upper b) ↦
    term x (e i) (diagonal g i)) Finset.univ ?_
  intro i _
  simp_rw [term_eq]
  have hc := diagonal_continuous i
  have hn (g : upper b) : |diagonal g i| ≠ 0 := abs_ne_zero.mpr (diagonal_ne _ _)
  refine Continuous.mul ?_ (Complex.continuous_ofReal.comp
    (hc.abs.rpow_const fun g ↦ Or.inl (hn g)))
  by_cases h : x.δ (e i)
  · simp only [h,ite_true]
    exact Complex.continuous_ofReal.comp (hc.div₀ hc.abs hn)
  · simp only [h]
    exact continuous_const

/-- For any numbering, the paper's $(\delta,\nu)$ gives the precise
positive parameter for the sign representation of the blocks. -/
theorem character_parameter (p : AR (diagram b hb)) (e : Slots b ≃ I) (g : upper b) :
    character (parameter (chars p) e) e g =
      (Real.sqrt (modulus g) : ℂ) * signs p g.val := by
  rw [modulus_sqrt,Complex.ofReal_prod,signs_diagonal,mul_comm,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [term_eq,parameter_δ,parameter_twice]
  rfl

end BMSZ.Theory.GLPrincipal
