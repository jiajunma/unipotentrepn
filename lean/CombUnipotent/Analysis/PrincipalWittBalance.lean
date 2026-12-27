import CombUnipotent.Analysis.PrincipalWitt

/-!
# Discrete comparison with compact Jacobians

Choose an integer within one of (r + h(r))/2. At this radius the
dilating and contracting coordinates both have an upper bound of
order exp(-r-h(r)). The null relation gives the same bound for the
remaining coordinate.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open Real MeasureTheory Finset

theorem balance {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hu : A+B+C = 1) (hn : B^2 ≤ 4*A*C)
    {h : ℝ → ℝ} (hf : ∀ s, exp (-(2*h s)) = exp (-(2*s))*A+B+exp (2*s)*C)
    {r : ℝ} (hl : -r ≤ h r) (hh : h r ≤ r) :
    ∃ n ∈ range (⌊r⌋₊+1), -(2*h n) ≤ 4-r-h r := by
  let n := ⌊(r+h r)/2⌋₊
  have hm : 0 ≤ (r+h r)/2 := by linarith
  have he : (n:ℝ) ≤ (r+h r)/2 := Nat.floor_le hm
  have he' : (r+h r)/2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨n,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith))),?_⟩
  have hA : A ≤ 1 := by linarith
  have Hc : C ≤ exp (-(2*(r+h r))) := by
    apply le_of_mul_le_mul_left _ (exp_pos (2*r))
    rw [← exp_add,show 2*r + -(2*(r+h r)) = -(2*h r) by ring,hf]
    exact le_add_of_nonneg_left (add_nonneg (mul_nonneg (exp_pos _).le ha) hb)
  have Hb : B ≤ 2 * exp (-r-h r) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq (exp _),← exp_add,
      show -r-h r+(-r-h r) = -(2*(r+h r)) by ring]
    refine hn.trans ?_
    exact mul_le_mul (by linarith) Hc hc (by norm_num)
  have Ha : exp (-(2*n)) * A ≤ exp 2 * exp (-r-h r) := by
    apply (mul_le_of_le_one_right (exp_pos _).le hA).trans
    rw [← exp_add,exp_le_exp]
    linarith
  have Hc' : exp (2*n) * C ≤ exp (-r-h r) := by
    apply (mul_le_mul_of_nonneg_left Hc (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  have H : exp 2 + 3 ≤ exp 4 := by
    rw [show (4:ℝ) = 2+2 by norm_num,exp_add]
    nlinarith [Real.add_one_le_exp 2]
  rw [← exp_le_exp,hf]
  refine (add_le_add (add_le_add Ha Hb) Hc').trans ?_
  rw [show 4-r-h r = 4+(-r-h r) by ring,exp_add]
  nlinarith [mul_le_mul_of_nonneg_right H (exp_pos (-r-h r)).le]

def step (r : ℝ) (n : ℕ) : ℝ := if 0 ≤ r then n else -(n:ℝ)

theorem balance_signed {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hu : A+B+C = 1) (hn : B^2 ≤ 4*A*C)
    {h : ℝ → ℝ} (hf : ∀ s, exp (-(2*h s)) = exp (-(2*s))*A+B+exp (2*s)*C)
    (r : ℝ) (hl : -|r| ≤ h r) (hh : h r ≤ |r|) :
    ∃ n ∈ range (⌊|r|⌋₊+1), -(2*h (step r n)) ≤ 4-|r|-h r := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr] at hl hh ⊢
    simp only [step,ite_eq_left hr]
    exact balance ha hb hc hu hn hf hl hh
  · have hr' := le_of_not_ge hr
    rw [abs_of_nonpos hr'] at hl hh ⊢
    have hf' (s : ℝ) : exp (-(2*h (-s))) = exp (-(2*s))*C+B+exp (2*s)*A := by
      rw [hf]
      ring_nf
    have h' := balance hc hb ha (by linarith) (by nlinarith) (h := fun s ↦ h (-s))
      hf' (r := -r) (by simpa using hl) (by simpa using hh)
    simpa only [step,ite_eq_right hr,neg_neg] using h'

/-- Three nonnegative squared coordinate lengths for each compact orbit. -/
def Profile (h : ℝ → ℝ) : Prop :=
  ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A+B+C = 1 ∧ B^2 ≤ 4*A*C ∧
    ∀ s, exp (-(2*h s)) = exp (-(2*s))*A+B+exp (2*s)*C

theorem Profile.range {h : ℝ → ℝ} (P : Profile h) (r : ℝ) :
    -|r| ≤ h r ∧ h r ≤ |r| := by
  obtain ⟨A,B,C,ha,hb,hc,hu,_,hf⟩ := P
  have h₁ : exp (-(2*|r|)) ≤ exp (-(2*h r)) := by
    rw [hf]
    calc
      _ = exp (-(2*|r|))*A + exp (-(2*|r|))*B + exp (-(2*|r|))*C := by
        rw [← mul_add, ← mul_add, hu, mul_one]
      _ ≤ _ := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [le_abs_self r])) ha)
        (mul_le_of_le_one_left hb (exp_le_one_iff.mpr (by linarith [abs_nonneg r]))))
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [neg_abs_le r])) hc)
  have h₂ : exp (-(2*h r)) ≤ exp (2*|r|) := by
    rw [hf]
    calc
      _ ≤ exp (2*|r|)*A + exp (2*|r|)*B + exp (2*|r|)*C := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [neg_abs_le r])) ha)
        (le_mul_of_one_le_left hb (one_le_exp_iff.mpr (by positivity))))
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [le_abs_self r])) hc)
      _ = _ := by rw [← mul_add, ← mul_add, hu, mul_one]
  rw [exp_le_exp] at h₁ h₂
  constructor <;> linarith

theorem Profile.pointwise {h : ℝ → ℝ} (P : Profile h) {ν : ℝ} (hν : 0 ≤ ν) (r : ℝ) :
    exp (ν*h r) ≤ exp (4*ν) * exp (-(ν*|r|)) *
      ∑ n ∈ Finset.range (⌊|r|⌋₊+1), exp (2*ν*h (step r n)) := by
  obtain ⟨hl,hh⟩ := P.range r
  obtain ⟨A,B,C,ha,hb,hc,hu,hn,hf⟩ := P
  obtain ⟨n,hN,he⟩ := balance_signed ha hb hc hu hn hf r hl hh
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun n ↦ exp (2*ν*h (step r n)))
      (fun _ _ ↦ (exp_pos _).le) hN) (by positivity))
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left he hν]

theorem profile {H : Type*} [Group H] [TopologicalSpace H] {B K : Subgroup H}
    (D : Frame B K) (h : NullOrbit D) (k : K) :
    Profile (fun r ↦ D.height (k * D.a r)) :=
  ⟨_,_,_,size_nonneg _,size_nonneg _,size_nonneg _,orbit_unit D k,
    orbit_null D h k,radial_energy D k⟩

end BMSZ.Analysis.Principal.Model.Witt
