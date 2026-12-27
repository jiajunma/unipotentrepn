import CombUnipotent.Analysis.Consequences
import CombUnipotent.Analysis.Parameters

/-!
# The split in the proof of Theorem 6.15

The group type is the source. The second oscillator uses max(0, ν⁺) dimensions.
When ν⁺ is negative there is no Cartan direction, and every growth parameter works.
The case ν = ν⁺ = 0 is separated from the almost square-integrability argument.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open Real MeasureTheory

def cut (s : Kind) (d : ℕ) := max 0 (s.nu d + s.extra)

/-- The six values of the size of the second oscillator in (6.10). -/
theorem cut_eq (s : Kind) (d : ℕ) :
    cut s d = match s with
      | .B => max (0 : ℝ) (d - 1)
      | .D | .Dstar => max (0 : ℝ) (d - 2)
      | .C | .M | .Cstar => (d : ℝ) := by
  cases s <;> simp [cut,Kind.nu,Kind.extra] <;> (congr 1; ring)

theorem cut_ge (s : Kind) (d : ℕ) : s.nu d ≤ cut s d := by
  refine le_trans ?_ (le_max_right _ _)
  exact le_add_of_nonneg_right (by cases s <;> norm_num [Kind.extra])

/-- A negative threshold forces real rank zero, also for the quaternionic signatures. -/
theorem rank_zero {s : Kind} {d n : ℕ} (hr : 2*n ≤ d) (h : s.nu d + s.extra < 0) :
    n = 0 := by
  suffices hd : (d : ℝ) < 2 by
    have : d < 2 := by exact_mod_cast hd
    omega
  cases s <;> simp only [Kind.nu,Kind.extra] at h <;> linarith

/-- At the exceptional equality CHH's almost square test on the zero-dimensional
factor has no positive decay. In type D the two-dimensional group occurs here. -/
theorem exceptional (s : Kind) (d : ℕ) (h : ¬ (0 < cut s d ∨ s.nu d < cut s d)) :
    ((s = .C ∨ s = .M) ∧ d = 0) ∨ (s = .D ∧ d = 2) := by
  have he : cut s d = 0 := le_antisymm (not_lt.mp (fun hp ↦ h (.inl hp))) (le_max_left _ _)
  have hn : s.nu d = 0 :=
    (le_antisymm (cut_ge s d) (not_lt.mp (fun hp ↦ h (.inr hp)))).trans he
  have ha : s.extra = 0 := by
    rw [cut,hn,zero_add] at he
    cases s <;> norm_num [Kind.extra] at he <;> norm_num [Kind.extra]
  cases s <;> simp_all [Kind.extra,Kind.nu]
  exact_mod_cast (sub_eq_zero.mp hn)

/-- Cartan and growth hypotheses for the source group.
Here d is the source dimension and N is the full target dimension. -/
structure Data {G : Type*} [MeasurableSpace G] (dg : Measure G)
    (s : Kind) (n d N : ℕ) (μ : ℝ) where
  rank : 2*n ≤ d
  size : s.nu d + s.extra ≤ N
  over : s.nu d + s.extra - N < μ
  Ξ : Coord n → ℝ
  U : Coord n → ℝ
  J : Coord n → ℝ
  T : Cartan dg J
  Y : Density (s.mult / 2) s.beta (s.nu d) J
  H : HC (s.mult / 2) s.beta (s.nu d) Ξ
  bounded : IsBounded s.mult μ Ξ U
  measurable : Measurable fun g ↦ (Ξ (T.coord g) : ℂ)

namespace Data

variable {G : Type*} [MeasurableSpace G] {dg : Measure G} {s : Kind}
  {n d N : ℕ} {μ : ℝ} (D : Data dg s n d N μ)

theorem mult_pos (s : Kind) : 0 < s.mult := by cases s <;> norm_num [Kind.mult]

include D in
theorem residual_nonneg : 0 ≤ (N : ℝ) - cut s d :=
  sub_nonneg.mpr (max_le (by positivity) D.size)

theorem adjusted : ∃ η : ℝ, cut s d - N < η ∧ IsBounded s.mult η D.Ξ D.U := by
  by_cases h : s.nu d + s.extra < 0
  · have h0 := rank_zero D.rank h
    subst n
    have hp := (mult_pos s).le
    obtain ⟨C,k,hC,hu⟩ := (isBounded_iff hp D.H).mp D.bounded
    refine ⟨cut s d - N + 1, by linarith,(isBounded_iff hp D.H).mpr ⟨C,k,hC,fun t ↦ ?_⟩⟩
    simpa [growth,mass] using hu t
  · exact ⟨μ,by rw [cut,max_eq_right (not_lt.mp h)]; exact D.over,D.bounded⟩

/-- Coefficient bound for the original representation times the residual oscillator. -/
def First (f : G → ℂ) : Prop :=
  Measurable f ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ g,
    ‖f g‖ ≤ A * exp (-(s.mult / 2) * (N - cut s d) * mass (D.T.coord g)) * D.U (D.T.coord g)

/-- One-variable oscillator bound on the weakly contained side. -/
def Last (f : G → ℂ) : Prop :=
  Measurable f ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ g,
    ‖f g‖ ≤ A * exp (-(s.mult / 2) * cut s d * mass (D.T.coord g))

def xi (g : G) : ℂ := D.Ξ (D.T.coord g)

theorem weighted {f : G → ℂ} (hf : D.First f) :
    Integrable (fun g ↦ f g * D.xi g) dg := by
  obtain ⟨hm,A,hA,hf⟩ := hf
  obtain ⟨η,hover,hU⟩ := D.adjusted
  apply positivity_test D.T D.Y D.H (mult_pos s) hU hover _
    (hm.mul D.measurable).aestronglyMeasurable hA
  intro g
  rw [Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (D.H.pos _).le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf g) (D.H.pos _).le

theorem product {f k : G → ℂ} (hf : D.First f) (hk : D.Last k) :
    Integrable (fun g ↦ f g * k g) dg := by
  obtain ⟨hm,A,hA,hf⟩ := hf
  obtain ⟨hl,B,hB,hk⟩ := hk
  apply haar_one D.T D.Y D.H (mult_pos s) s.beta_pos.le D.bounded
    (M := N) (by linarith [D.over,cut_ge s d,
      show 0 ≤ s.extra by cases s <;> norm_num [Kind.extra]]) _
    (hm.mul hl).aestronglyMeasurable (mul_nonneg hA hB)
  intro g
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul (hf g) (hk g) (norm_nonneg _) ((norm_nonneg _).trans (hf g))).trans_eq ?_
  rw [show -(s.mult / 2) * N * mass (D.T.coord g) =
    -(s.mult / 2) * (N - cut s d) * mass (D.T.coord g) +
    -(s.mult / 2) * cut s d * mass (D.T.coord g) by ring,exp_add]
  ring

theorem powers {k : G → ℂ} (hk : D.Last k) (h : 0 < cut s d ∨ s.nu d < cut s d)
    (p : ℝ) (hp : 2 < p) : Integrable (fun g ↦ ‖k g‖ ^ p) dg := by
  obtain ⟨hm,A,hA,hk⟩ := hk
  exact almost_square D.T D.Y (mult_pos s) s.beta_pos.le (cut_ge s d) h p hp k hm hA hk
    (le_max_left _ _)

end Data
end BMSZ.Analysis.Positive
