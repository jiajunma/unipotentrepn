import CombUnipotent.Analysis.PrincipalSeries
import CombUnipotent.Analysis.SphericalVectorIwasawa

/-!
# The Iwasawa height of the rank-one quaternionic principal series

We use the two complex coordinates of each quaternion in a Witt frame.
The group data below specify linear actions on this six-dimensional
complex space and a global AN × K factorization. No estimates on
singular values or bounds on the projection enter the data.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model
open MeasureTheory Real BMSZ.Analysis.Positive

abbrev Quat := ℂ × ℂ
abbrev Space := Quat × Quat × Quat

def size (q : Quat) : ℝ := ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2
def energy (x : Space) : ℝ := size x.1 + size x.2.1 + size x.2.2
def first (q : Quat) : Space := (q,0,0)
def e : Quat := (1,0)

theorem size_nonneg (q : Quat) : 0 ≤ size q := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem size_smul (c : ℝ) (q : Quat) : size (c • q) = c ^ 2 * size q := by
  simp only [size, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, mul_add]

theorem energy_first (q : Quat) : energy (first q) = size q := by
  simp [energy, first, size]

theorem size_e : size e = 1 := by simp [size,e]

def diagonal (r : ℝ) (x : Space) : Space :=
  (exp r • x.1, x.2.1, exp (-r) • x.2.2)

theorem diagonal_bounds (r : ℝ) (x : Space) (hx : energy x = 1) :
    exp (-|r|) ^ 2 ≤ energy (diagonal r x) ∧ energy (diagonal r x) ≤ exp |r| ^ 2 := by
  have hm {a b : ℝ} (h : a ≤ b) : exp a ^ 2 ≤ exp b ^ 2 :=
    pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr h) _
  have h₁ := hm (neg_abs_le r)
  have h₂ := hm (le_abs_self r)
  have h₃ := hm (neg_le_neg (le_abs_self r))
  have h₄ := hm (neg_le_abs r)
  have h₅ : exp (-|r|) ^ 2 ≤ 1 := by simp
  have h₆ : 1 ≤ exp |r| ^ 2 := by simp
  have hl := size_nonneg x.1
  have hz := size_nonneg x.2.1
  have hr := size_nonneg x.2.2
  simp only [diagonal,energy,size_smul]
  constructor
  · rw [← mul_one (exp (-|r|) ^ 2), ← hx]
    simp only [energy,mul_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ hl)
      (mul_le_of_le_one_left hz h₅)) (mul_le_mul_of_nonneg_right h₃ hr)
  · rw [← mul_one (exp |r| ^ 2), ← hx]
    simp only [energy,mul_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₂ hl)
      (le_mul_of_one_le_left hz h₆)) (mul_le_mul_of_nonneg_right h₄ hr)

/-- The determinant of the two-by-two complex matrix of a quaternion. -/
def det (q : Quat) : ℂ := q.1 * star q.1 - q.2 * (-star q.2)

theorem det_eq (q : Quat) : det q = (size q : ℂ) := by
  simp [det,size,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem det_unit (q : Quat) (hq : size q = 1) (u : ℝ) :
    ‖det (exp u • q)‖⁻¹ = exp (-2*u) := by
  rw [det_eq,size_smul,hq,mul_one,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    sq,← exp_add,← exp_neg]
  ring_nf

variable {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}

/-- An orthonormal Witt frame, with the positive isotropic line first. -/
structure Frame (B K : Subgroup G) extends ANCoordinates B K where
  act : G →* (Space →ₗ[ℝ] Space)
  a : ℝ → G
  cont_a : Continuous a
  torus : ∀ r x, act (a r) x = diagonal r x
  compact : ∀ (k : K) x, energy (act k x) = energy x
  u : B → ℝ
  cont_u : Continuous u
  line : ∀ (b : B) q, act b (first q) = first (exp (u b) • q)

namespace Frame
variable (D : Frame B K)

theorem u_mul (b c : B) : D.u (b*c) = D.u b + D.u c := by
  have h := D.line (b*c) e
  rw [Subgroup.coe_mul,map_mul,mul_apply_eq_comp,D.line,D.line,smul_smul,← exp_add] at h
  have h' := congrArg (fun x : Space ↦ x.1.1.re) h.symm
  apply exp_injective
  simpa only [first,e,Prod.smul_fst,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one] using h'

theorem u_one : D.u 1 = 0 := by
  have h := D.u_mul 1 1
  rw [one_mul] at h
  linarith

theorem u_inv (b : B) : D.u b⁻¹ = -D.u b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← D.u_mul,inv_mul_cancel,D.u_one]

def height (x : G) := D.u (D.β x)

theorem cont_height : Continuous D.height := D.cont_u.comp D.cont_β

theorem height_mul (x y : G) : D.height (x*y) = D.height x + D.height ((D.κ x : G)*y) := by
  unfold height
  rw [D.β_mul,D.u_mul]

theorem height_K (k : K) : D.height k = 0 := by
  have h : D.β k = 1 := by simpa using D.read_β 1 k
  rw [height,h,D.u_one]

theorem height_right (x : G) (k : K) : D.height (x*k) = D.height x := by
  rw [D.height_mul, ← Subgroup.coe_mul, D.height_K, add_zero]

theorem inverse (x : G) :
    energy (D.act x⁻¹ (first e)) = exp (-D.height x) ^ 2 := by
  have h : x⁻¹ = ((D.κ x)⁻¹ : K) * (↑((D.β x)⁻¹) : G) := by
    rw [Subgroup.coe_inv,Subgroup.coe_inv,← mul_inv_rev,D.reconstruct]
  rw [h,map_mul,mul_apply_eq_comp,D.compact,D.line,energy_first,size_smul,size_e,
    mul_one,D.u_inv,height]

theorem bounds (r : ℝ) (k : K) :
    exp (-|r|) ≤ exp (-D.height (k * D.a r)) ∧ exp (-D.height (k * D.a r)) ≤ exp |r| := by
  have hx : energy (D.act ((k⁻¹ : K) : G) (first e)) = 1 := by
    rw [D.compact, energy_first, size_e]
  have h := diagonal_bounds (-r) _ hx
  have ha : D.act (D.a r)⁻¹ (D.act ((k⁻¹ : K) : G) (first e)) =
      diagonal (-r) (D.act ((k⁻¹ : K) : G) (first e)) := by
    suffices ∀ x, D.act (D.a r)⁻¹ x = diagonal (-r) x from this _
    intro x
    have hh : D.act (D.a r) (diagonal (-r) x) = x := by
      rw [D.torus]
      simp only [diagonal,neg_neg,smul_smul,← exp_add,add_neg_cancel,neg_add_cancel,
        exp_zero,one_smul,Prod.mk.eta]
    calc
      _ = D.act (D.a r)⁻¹ (D.act (D.a r) (diagonal (-r) x)) := congrArg _ hh.symm
      _ = _ := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl
  rw [abs_neg,← ha, ← mul_apply_eq_comp,← map_mul,Subgroup.coe_inv,← mul_inv_rev,
    D.inverse] at h
  exact ⟨le_of_sq_le_sq h.1 (exp_pos _).le, le_of_sq_le_sq h.2 (exp_pos _).le⟩

variable [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K] (dk : Measure K)

def projection : Projection dk where
  height r k := D.height (k * D.a (r 0))
  measurable _r := (D.cont_height.comp (continuous_subtypeVal.mul continuous_const)).measurable
  inverse r := D.bounds (r 0)

theorem measurable : Measurable (Function.uncurry (D.projection dk).height) :=
  (D.cont_height.comp ((continuous_subtypeVal.comp continuous_snd).mul
    (D.cont_a.comp ((continuous_apply _).comp continuous_fst)))).measurable

end Frame
end BMSZ.Analysis.Principal.Model
