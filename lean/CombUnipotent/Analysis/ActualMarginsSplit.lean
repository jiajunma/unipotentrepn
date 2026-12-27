import CombUnipotent.Analysis.ActualMargins

/-!
# Lemma 7.11 for actual split signatures

The test below concerns the specific exponent proved for the first
lift. It does not preclude a stronger estimate for a particular input.
-/

noncomputable section
namespace BMSZ.Analysis.ActualMargins
open RootDensity

/-- Half the split ambient dimension in (7.20). -/
def half (s : Signature) : ℕ :=
  match s.kind with
  | .B | .D => s.dim - 1
  | .C | .M => s.dim + 1
  | .Cstar | .Dstar => s.dim

/-- The actual signatures in (7.9) and (7.20), with k equal to s.dim.
The split residual space has signature (κ,κ). -/
structure Split (s a b : Signature) (κ : ℕ) : Prop where
  size : 2 ≤ s.dim
  src : a.kind = s.kind.dual
  tgt : b.kind = s.kind.dual
  left : b.p = a.p + κ
  right : b.q = a.q + κ
  ambient : a.dim + κ = half s

variable {s a b : Signature} {κ : ℕ} (h : Split s a b κ)
include h

theorem Split.target : b.dim = a.dim + 2*κ := by
  rw [Signature.dim, Signature.dim, h.left, h.right]
  omega

theorem Split.total : (a.dim : ℝ) + b.dim = s.kind.doubled s.dim := by
  have he : a.dim + b.dim = 2 * half s := by rw [← h.ambient,h.target]; omega
  have he' : (a.dim : ℝ) + b.dim = 2 * (half s : ℝ) := by exact_mod_cast he
  have hk : 1 ≤ s.dim := le_trans (by decide : 1 ≤ (2 : ℕ)) h.size
  rw [he']
  unfold half
  cases s.kind <;> simp [Kind.doubled,Nat.cast_sub hk]

theorem Split.kappa : s.kind.p₀ s.dim a.dim = (κ : ℝ) := by
  rw [← Kind.kappa_eq,← h.total,h.target]
  push_cast
  ring

theorem Split.kappa_even (hs : s.kind = .Cstar ∨ s.kind = .Dstar) : κ % 2 = 0 := by
  have ha := dim_parity a
  have hk := dim_parity s
  have he := h.ambient
  rw [h.src] at ha
  rcases hs with hs|hs <;> simp [half,hs,Kind.dual] at ha hk he <;> omega

theorem Split.ambient_gap :
    second s a b = if s.kind = .Dstar then 6 else 2 := by
  rw [second,h.total,Kind.doubled_margin]

theorem Split.first_gap (μ : ℝ) :
    first s a μ = μ + κ + 1 + if s.kind = .Cstar then 2 else 0 := by
  have he := s.kind.hypothesis_10_1 s.dim a.dim
  rw [h.kappa] at he
  rw [first,h.src]
  linarith

omit h in
/-- The coefficient exponent of the first lift guaranteed by the joint estimate. -/
def exponent (s a : Signature) (μ : ℝ) :=
  (a.dim : ℝ) - s.kind.nu s.dim - loss s.kind.delta (first s a μ)

/-- The first-lift condition printed in Lemma 7.11. -/
theorem Split.lemma_7_11_first (μ : ℝ) :
    0 < first s a μ ↔ -(κ : ℝ) - (if s.kind = .Cstar then 3 else 1) < μ := by
  rw [h.first_gap]
  split <;> constructor <;> intro h' <;> linarith

/-- Sharp tests for this exponent. In particular the corrected ordinary
threshold gives the full hypothesis of Theorems 7.12 and 10.2. -/
theorem Split.lemma_7_11_second {μ : ℝ} (hd : 0 < first s a μ) :
    (s.kind.nu s.dim - b.dim < exponent s a μ ↔ -(κ : ℝ) - 1 < μ) ∧
    (s.kind.nu s.dim + s.kind.extra - b.dim < exponent s a μ ↔
      -(κ : ℝ) - (if s.kind = .B ∨ s.kind = .Cstar then 0 else 1) < μ) := by
  have hm := second_margin a.dim b.dim (s.kind.nu s.dim) (first s a μ)
    s.kind.delta s.kind.extra
  unfold exponent
  rw [hm.1,hm.2,← lt_sub_iff_add_lt,← second,h.ambient_gap,h.first_gap]
  rw [h.first_gap] at hd
  cases e : s.kind <;> rw [e] at hd <;>
    norm_num [Kind.delta,Kind.mult,Kind.extra,loss,max_lt_iff] at hd ⊢ <;>
    repeat' first | constructor | (intro h'; linarith)

theorem Split.theorem_7_12 {μ : ℝ} (hp : -(κ : ℝ) - 1 < μ) :
    0 < first s a μ ∧ 0 < second s a b ∧ s.kind.delta < first s a μ + second s a b ∧
    s.kind.nu s.dim - b.dim < exponent s a μ := by
  rw [← h.kappa] at hp
  obtain ⟨hd,he,hs⟩ := s.kind.section_ten hp
  have hD : 0 < first s a μ := by rw [first,h.src]; exact hd
  exact ⟨hD,by rw [second,h.total]; exact he,by rw [second,h.total,first,h.src]; exact hs,
    (h.lemma_7_11_second hD).1.mpr (by rwa [h.kappa] at hp)⟩

end BMSZ.Analysis.ActualMargins
