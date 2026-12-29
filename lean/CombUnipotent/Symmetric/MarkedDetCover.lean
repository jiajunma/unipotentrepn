import CombUnipotent.Symmetric.MarkedOrdinary

/-!
# The determinant double cover of the numbered unitary torus

The determinant is the product of all eigenvalues, including both entries
of every complex pair. The section obtained from a logarithm is only used
to choose a point of each fiber.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Finset
open scoped Classical ComplexConjugate

variable {n : ℕ} (x : Marked n)

def determinant : x.torus true →* ℂˣ where
  toFun z := ∏ i, z.val i
  map_one' := by simp
  map_mul' z y := by simp [prod_mul_distrib]

theorem determinant_val (z : x.torus true) : (x.determinant z : ℂ) = ∏ i, values z i :=
  map_prod (Units.coeHom ℂ) (fun i ↦ z.val i) univ

theorem determinant_diag (z : x.torus true) :
    (x.determinant z : ℂ) = (Matrix.diagonal (values z)).det := by
  rw [x.determinant_val, Matrix.det_diagonal]

theorem determinant_char (z : x.torus true) :
    x.latticeChar true 1 z = (x.determinant z : ℂ) := by
  simp [latticeChar, determinant_val]

theorem determinant_norm (z : x.torus true) :
    (x.determinant z : ℂ) * conj (x.determinant z : ℂ) = 1 := by
  rw [x.determinant_val, map_prod]
  conv_lhs => lhs; rw [← Equiv.prod_comp x.partner (values z)]
  rw [← prod_mul_distrib]
  refine prod_eq_one fun i _ ↦ ?_
  rw [values_partner, ite_eq_left rfl]
  exact inv_mul_cancel₀ (by simpa using values_ne z i)

def detCover : Subgroup (x.torus true × ℂˣ) where
  carrier := {p | p.2 ^ 2 = x.determinant p.1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change (g * h).2 ^ 2 = x.determinant (g * h).1
    change g.2 ^ 2 = x.determinant g.1 at hg
    change h.2 ^ 2 = x.determinant h.1 at hh
    rw [Prod.snd_mul, Prod.fst_mul, mul_pow, hg, hh, map_mul]
  inv_mem' {g} hg := by
    change (g⁻¹).2 ^ 2 = x.determinant (g⁻¹).1
    change g.2 ^ 2 = x.determinant g.1 at hg
    rw [Prod.snd_inv, Prod.fst_inv, inv_pow, hg, map_inv]

namespace Det

def project : x.detCover →* x.torus true :=
  (MonoidHom.fst _ _).comp x.detCover.subtype

def phase : x.detCover →* ℂ :=
  (Units.coeHom ℂ).comp ((MonoidHom.snd _ _).comp x.detCover.subtype)

def deck : x.detCover :=
  ⟨(1, -1), by change (-1 : ℂˣ) ^ 2 = x.determinant 1; simp⟩

variable {x}

theorem phase_ne (g : x.detCover) : phase x g ≠ 0 := g.val.2.ne_zero

theorem phase_sq (g : x.detCover) : phase x g ^ 2 = (x.determinant (project x g) : ℂ) :=
  congrArg (Units.val : ℂˣ → ℂ) g.property

@[ext] theorem ext {g h : x.detCover} (hp : project x g = project x h)
    (hz : phase x g = phase x h) : g = h :=
  Subtype.ext (Prod.ext hp (Units.ext hz))

theorem deck_ne (x : Marked n) : deck x ≠ 1 := by
  intro h
  have he := congrArg (phase x) h
  change (-1 : ℂ) = 1 at he
  norm_num at he

theorem fiber {g h : x.detCover} (hp : project x g = project x h) :
    g = h ∨ g = deck x * h := by
  have hz := phase_sq g
  rw [hp, ← phase_sq h, sq_eq_sq_iff_eq_or_eq_neg] at hz
  rcases hz with hz | hz
  · exact .inl (ext hp hz)
  · right
    apply ext
    · change project x g = 1 * project x h
      rw [hp, one_mul]
    · change phase x g = (-1 : ℂ) * phase x h
      rw [neg_one_mul, hz]

theorem kernel (g : x.detCover) : project x g = 1 ↔ g = 1 ∨ g = deck x := by
  constructor
  · intro h
    simpa using fiber (g := g) (h := 1) h
  · rintro (rfl | rfl) <;> rfl

def sectionOf (z : x.torus true) : x.detCover :=
  let d : ℂ := (x.determinant z : ℂ)
  ⟨(z, Units.mk0 (Complex.exp (Complex.log d / 2)) (Complex.exp_ne_zero _)), by
    apply Units.ext
    change Complex.exp (Complex.log d / 2) ^ 2 = d
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (x.determinant z).ne_zero]⟩

theorem onto (x : Marked n) : Function.Surjective (project x) := fun z ↦ ⟨sectionOf z, rfl⟩

end Det

end BMSZ.Counting.Symmetric.Marked
