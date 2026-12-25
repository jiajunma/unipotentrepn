import CombUnipotent.Analysis.Integral

/-!
# Numerical hypotheses in §§6, 7 and 10

The type refers to the target of the first lift. The constants use the dimensions
of the defining complex spaces, including in the two quaternionic types.
-/

noncomputable section
namespace BMSZ.Analysis

inductive Kind where
  | B | C | D | M | Cstar | Dstar
  deriving DecidableEq, Repr

namespace Kind

def dual : Kind → Kind
  | B => M
  | M => B
  | C => D
  | D => C
  | Cstar => Dstar
  | Dstar => Cstar

/-- Multiplicity of a positive Cartan eigenvalue in the defining representation. -/
def mult : Kind → ℝ
  | Cstar | Dstar => 2
  | _ => 1

def alpha (s : Kind) := s.mult / 2
def beta (s : Kind) := s.mult ^ 2
def delta (s : Kind) := 2 * s.mult

/-- Dimension shift from the dual to the original group. -/
def shift : Kind → ℝ
  | B => 1
  | C | Cstar => -1
  | D | Dstar | M => 0

/-- Formula (6.4). -/
def nu (s : Kind) (N : ℝ) : ℝ :=
  match s with
  | B | D => N - 2
  | C | M => N
  | Cstar => N - 1
  | Dstar => N - 3

/-- Increase of ν for overconvergence. -/
def extra : Kind → ℝ
  | B | Cstar | Dstar => 1
  | _ => 0

/-- Dimension of the split group in (7.20) with intermediate dimension N. -/
def doubled (s : Kind) (N : ℝ) : ℝ :=
  match s with
  | B | D => 2 * (N - 1)
  | C | M => 2 * (N + 1)
  | Cstar | Dstar => 2 * N

/-- Parameter p₀ from §10.2. -/
def p₀ (s : Kind) (N N' : ℝ) : ℝ :=
  match s with
  | B | D => N - N' - 1
  | C | M => N - N' + 1
  | Cstar | Dstar => N - N'

theorem alpha_pos (s : Kind) : 0 < s.alpha := by cases s <;> norm_num [alpha, mult]

theorem beta_pos (s : Kind) : 0 < s.beta := by cases s <;> norm_num [beta, mult]

theorem delta_pos (s : Kind) : 0 < s.delta := by cases s <;> norm_num [delta, mult]

theorem beta_eq (s : Kind) : s.beta = s.alpha * s.delta := by
  unfold beta alpha delta
  ring

theorem dual_mult (s : Kind) : s.dual.mult = s.mult := by cases s <;> rfl

/-- The second margin for the split signatures of §7.3. -/
theorem doubled_margin (s : Kind) (N : ℝ) :
    s.doubled N - 2 * s.nu N =
      if s = .Dstar then 6 else 2 := by
  cases s <;> simp [doubled, nu] <;> ring

theorem doubled_over (s : Kind) (N : ℝ) : s.extra < s.doubled N - 2 * s.nu N := by
  rw [doubled_margin]
  cases s <;> norm_num [extra]

/-- Both routes through (7.7) have positive margin, including the route through
the lift of the trivial representation. -/
theorem both_orders {δ D E : ℝ} (hd : 0 < D) (he : 0 < E) (h : δ < D + E) :
    loss δ D < E ∧ loss δ E < D := by
  simp only [loss, max_lt_iff]
  constructor <;> constructor <;> linarith

/-- In Theorem 7.12 and Theorem 10.2 the published input hypothesis already
gives both margins. Here E is the number on the left of doubled_margin. -/
theorem section_ten (s : Kind) {μ N N' : ℝ} (h : -(s.p₀ N N') - 1 < μ) :
    let D := μ + N - s.dual.nu N'
    let E := s.doubled N - 2 * s.nu N
    0 < D ∧ 0 < E ∧ s.delta < D + E := by
  cases s <;> simp [p₀, dual, nu, doubled, delta, mult] at h ⊢ <;>
    repeat' first | constructor | linarith

/-- Formula (7.20) with the extra two dimensions in the quotient of part (d)
also has both margins. This statement is only used when its first margin holds. -/
theorem smaller_Cstar {N N' μ : ℝ} (h : Kind.Dstar.nu N' - (N - 2) < μ) :
    let D := μ + (N - 2) - Kind.Dstar.nu N'
    let E := Kind.Cstar.doubled N - 2 * Kind.Cstar.nu (N - 2)
    0 < D ∧ 0 < E ∧ Kind.Cstar.delta < D + E := by
  simp [doubled, nu, delta, mult] at h ⊢
  repeat' first | constructor | linarith

/-- Use the dimensions after one and two successive row deletions in Theorem 10.9. -/
theorem induction_margin (s : Kind) (M r₁ r₂ : ℝ) :
    let N := M + s.shift
    let N' := M - r₁ + s.dual.shift
    let N₂ := M - r₁ - r₂ + s.shift
    let μ := N₂ - s.dual.nu N'
    μ + N - s.dual.nu N' = r₁ - r₂ + s.delta := by
  cases s <;> simp [dual, shift, nu, delta, mult] <;> ring

/-- The induction meets the original growth exponent, the numerical hypotheses
of Theorems 6.14 and 10.2, and the strict second overconvergence inequality. -/
theorem induction_bounds (s : Kind) {M r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₂ ≤ r₁) :
    let N := M + s.shift
    let N' := M - r₁ + s.dual.shift
    let N₂ := M - r₁ - r₂ + s.shift
    let μ := N₂ - s.dual.nu N'
    let D := μ + N - s.dual.nu N'
    s.delta ≤ D ∧ loss s.delta D = 0 ∧
    s.dual.nu N' + s.dual.extra ≤ N ∧ s.dual.nu N' + s.dual.extra - N < μ ∧
    -(s.p₀ N N') - 1 < μ ∧
    s.extra + loss s.delta D < s.doubled N - 2 * s.nu N := by
  dsimp only
  rw [induction_margin s M r₁ r₂]
  have h : s.delta ≤ r₁ - r₂ + s.delta := by linarith
  rw [loss_zero h, add_zero]
  refine ⟨h, rfl, ?_, ?_, ?_, s.doubled_over _⟩ <;>
    cases s <;> simp [dual, shift, nu, extra, p₀] <;> linarith

end Kind

end BMSZ.Analysis
