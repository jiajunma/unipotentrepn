import CombUnipotent.Analysis.ActualExtensionCutoff
import CombUnipotent.Analysis.PositiveRallis

/-!
# The two oscillator dimensions in Theorem 6.15

A compatible choice of classical signatures for both pieces, including
the pullback from the linear symplectic group when the target is odd
orthogonal. The cut may have size zero.
-/

noncomputable section
namespace BMSZ.Analysis.ActualExtension
open RootDensity

/-- Size of the piece on which weak containment is used. -/
def size (a : Signature) : ℕ :=
  match a.kind with
  | .B => a.dim - 1
  | .D | .Dstar => a.dim - 2
  | .C | .M | .Cstar => a.dim

private theorem truncated (d k : ℕ) : ((d-k : ℕ) : ℝ) = max 0 ((d : ℝ) - k) := by
  rcases le_total k d with h|h
  · have hh : (k : ℝ) ≤ d := by exact_mod_cast h
    rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr hh)]
  · have hh : (d : ℝ) ≤ k := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr hh)]

theorem size_cast (a : Signature) : (size a : ℝ) = Positive.cut a.kind a.dim := by
  rw [Positive.cut_eq]
  unfold size
  cases a.kind <;> simp [truncated]

theorem size_even (a : Signature) : size a % 2 = 0 := by
  have hd := ActualMargins.dim_parity a
  unfold size
  cases e : a.kind <;> simp [e] at hd <;> simp only <;> omega

variable {a s : Signature}

/-- The hypothesis of Lemma 6.13 already suffices for this integer split. -/
theorem size_le (ha : a.kind = s.kind.dual) (hn : a.kind.nu a.dim ≤ s.dim) :
    size a ≤ s.dim := by
  have hp := (ActualMargins.parity_extra s a ha).mp hn
  have hu : (size a : ℝ) ≤ s.dim := by
    rw [size_cast,Positive.cut]
    exact max_le (Nat.cast_nonneg _) hp
  exact_mod_cast hu

/-- On a balanced target split the size equally. In the other cases
use the positive coordinate first and the negative coordinate for the rest. -/
def takeP (s : Signature) (m : ℕ) : ℕ :=
  match s.kind with
  | .C | .M | .Dstar => m/2
  | .B | .D | .Cstar => min s.p m

/-- The even orthogonal piece has type D even if the target has type B. -/
def lastKind (s : Signature) := if s.kind = .B then Kind.D else s.kind

theorem split_valid {m : ℕ} (hm : m ≤ s.dim) (he : m % 2 = 0) :
    let p := takeP s m
    let q := m - p
    p ≤ s.p ∧ q ≤ s.q ∧ p + q = m ∧
    Valid s.kind (s.p - p) (s.q - q) ∧ Valid (lastKind s) p q := by
  have hv := s.valid
  rw [Signature.dim] at hm
  unfold takeP lastKind
  cases e : s.kind <;> rw [e] at hv <;> simp [Valid] at hv ⊢ <;> omega

/-- First piece x and final piece y. The first is tensored with the
given representation. The final one supplies the tempered coefficient. -/
structure Pieces (s a x y : Signature) : Prop where
  dual : a.kind = s.kind.dual
  first : x.kind = s.kind
  last : y.kind = lastKind s
  p : x.p + y.p = s.p
  q : x.q + y.q = s.q
  cut : y.dim = size a

theorem pieces (ha : a.kind = s.kind.dual) (hn : a.kind.nu a.dim ≤ s.dim) :
    ∃ x y, Pieces s a x y := by
  let p := takeP s (size a)
  let q := size a - p
  obtain ⟨hp,hq,hpq,hx,hy⟩ := split_valid (size_le ha hn) (size_even a)
  exact ⟨⟨s.kind,s.p-p,s.q-q,hx⟩,⟨lastKind s,p,q,hy⟩,
    ⟨ha,rfl,rfl,Nat.sub_add_cancel hp,Nat.sub_add_cancel hq,hpq⟩⟩

variable {x y : Signature} (h : Pieces s a x y)
include h

theorem Pieces.total : x.dim + y.dim = s.dim := by
  have := h.p
  have := h.q
  simp only [Signature.dim]
  omega

theorem Pieces.dimensions :
    (x.dim : ℝ) = (s.dim : ℝ) - Positive.cut a.kind a.dim ∧
    (y.dim : ℝ) = Positive.cut a.kind a.dim := by
  have he : (x.dim : ℝ) + y.dim = s.dim := by exact_mod_cast h.total
  rw [← size_cast,← h.cut]
  exact ⟨by linarith,rfl⟩

theorem Pieces.kinds : x.kind.dual = a.kind ∧ y.kind.dual = Positive.source a.kind := by
  rw [h.first,h.last,h.dual,lastKind]
  cases s.kind <;> simp [Kind.dual,Positive.source]

theorem Pieces.multiplicities : x.kind.mult = a.kind.mult ∧ y.kind.mult = a.kind.mult := by
  rw [h.first,h.last,h.dual,lastKind,Kind.dual_mult]
  cases s.kind <;> simp [Kind.mult]

theorem Pieces.weak_size : a.kind.nu a.dim ≤ y.dim := by
  rw [h.dimensions.2]
  exact Positive.cut_ge _ _

end BMSZ.Analysis.ActualExtension
