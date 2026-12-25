import CombUnipotent.CountingProof.BadGL
import CombUnipotent.CountingProof.ABranching
import CombUnipotent.Orbit.RowModel

/-!
# Signatures in the mixed-parity reduction, Counting (2.10)–(2.14)

The labels I and II are relative to the choice of orientation in (8.4).
They are needed only for a nonempty very even diagram in D*.
-/

namespace BMSZ.Counting
open Analysis (Kind)
open DualPart Orbit

inductive Branch where
  | I | II
  deriving DecidableEq, Repr

/-- The orientation convention of (8.4), given the number of negative coordinates. -/
def branch (nb negative : ℕ) : Branch :=
  if negative % 2 = (nb/2) % 2 then .I else .II

theorem branch_change (nb negative : ℕ) :
    branch nb negative ≠ branch nb (negative+1) := by
  unfold branch
  split_ifs <;> first | decide | omega

def good (xs : DualPart) (s : Kind) := goodRows xs (root s)
def bad (xs : DualPart) (s : Kind) := glColumns xs (root s)
def nb (xs : DualPart) (s : Kind) := (bad xs s).sum

/-- The signature must have the correct total dimension. In C*, both
components are complex dimensions, even for the compact real forms. -/
structure Form (xs : DualPart) (s : Kind) (z : Signs) : Prop where
  dimension : z.1 + z.2 = orbitDim xs (root s)
  allowed : RowOK s z

def Fits (xs : DualPart) (s : Kind) (z : Signs) : Prop :=
  nb xs s ≤ z.1 ∧ nb xs s ≤ z.2

def Exceptional (xs : DualPart) (s : Kind) : Prop :=
  s = .Dstar ∧ xs ≠ [] ∧ good xs s = []

def Relevant (xs : DualPart) (s : Kind) (z : Signs) (i : Branch) : Prop :=
  Fits xs s z ∧ (Exceptional xs s → i = .I)

instance (xs : DualPart) (s : Kind) (z : Signs) : Decidable (Fits xs s z) := by
  unfold Fits; infer_instance

instance (xs : DualPart) (s : Kind) : Decidable (Exceptional xs s) := by
  unfold Exceptional; infer_instance

instance (xs : DualPart) (s : Kind) (z : Signs) (i : Branch) :
    Decidable (Relevant xs s z i) := by unfold Relevant; infer_instance

def reduced (xs : DualPart) (s : Kind) (z : Signs) := TypeA.residual z (nb xs s)

variable {xs : DualPart} {s : Kind} {z : Signs} {i : Branch}

theorem nb_even (h : DualOrbit xs (root s)) (hq : quaternionic s) : nb xs s % 2 = 0 := by
  apply h.half_even
  cases s <;> first | contradiction | decide

theorem form_split (h : DualOrbit xs (root s)) (hz : Form xs s z) :
    z.1 + z.2 = orbitDim (good xs s) (root s) + 2 * nb xs s :=
  hz.dimension.trans h.dimension_split

theorem fits_balanced (h : DualOrbit xs (root s)) (hz : Form xs s z) (ho : oddFree s = false) :
    Fits xs s z := by
  have hd := form_split h hz
  have hb := hz.allowed
  simp only [RowOK,ho,Bool.false_eq_true,↓reduceIte] at hb
  unfold Fits
  omega

/-- The numerical test in Proposition 2.19(b), with the exceptional branch kept separate. -/
theorem prop_2_19 (h : DualOrbit xs (root s)) (hz : Form xs s z) :
    Relevant xs s z i ↔
      ((oddFree s = true ∧ nb xs s ≤ z.1 ∧ nb xs s ≤ z.2) ∨ oddFree s = false) ∧
      (Exceptional xs s → i = .I) := by
  unfold Relevant
  apply and_congr_left'
  cases ho : oddFree s
  · simp [fits_balanced h hz ho]
  · simp [Fits]

theorem exceptional_iff :
    Exceptional xs s ↔ s = .Dstar ∧ xs ≠ [] ∧ ∀ x ∈ xs, x%2 = 0 := by
  unfold Exceptional
  rw [very_even_good_empty]
  exact and_congr_right fun hs ↦ by subst s; rfl

theorem unique_relevant (h : DualOrbit xs (root s)) (hz : Form xs s z)
    (he : Exceptional xs s) : Relevant xs s z i ↔ i = .I := by
  have hf := fits_balanced h hz (by rw [he.1]; rfl)
  simp [Relevant,hf,he]

theorem reduced_form (h : DualOrbit xs (root s)) (hz : Form xs s z) (hf : Fits xs s z) :
    Form (good xs s) s (reduced xs s z) := by
  have hd := form_split h hz
  unfold Fits at hf
  constructor
  · dsimp only [reduced,TypeA.residual]
    omega
  · have hb := hz.allowed
    unfold RowOK at hb ⊢
    split at hb
    · rename_i ho
      rw [ite_eq_left ho]
      intro hq
      have hn := nb_even h hq
      obtain ⟨_,_⟩ := hb hq
      dsimp only [bothEven,reduced,TypeA.residual]
      omega
    · rename_i ho
      rw [ite_eq_right ho]
      dsimp only [reduced,TypeA.residual]
      rw [hb]

/-- Even when the two indices differ, the real group in (2.13) is unique. -/
theorem residual_iff (h : DualOrbit xs (root s)) (hz : Form xs s z) :
    Fits xs s z ↔ ∃! w : Signs, Form (good xs s) s w ∧
      (w.1 + nb xs s,w.2 + nb xs s) = z := by
  constructor
  · intro hf
    refine ⟨reduced xs s z,⟨reduced_form h hz hf,?_⟩,?_⟩
    · exact Prod.ext (Nat.sub_add_cancel hf.1) (Nat.sub_add_cancel hf.2)
    · rintro ⟨p,q⟩ ⟨_,rfl⟩
      simp [reduced,TypeA.residual]
  · rintro ⟨⟨p,q⟩,⟨_,rfl⟩,_⟩
    simp [Fits]

theorem residual_model (h : DualOrbit xs (root s)) (hz : Form xs s z) (hf : Fits xs s z) :
    let Y := RowModel.model s (reduced xs s z)
    RowType Y.space s 0 ∧ Y.space.gradingSignature = reduced xs s z ∧
    Module.finrank ℂ Y.V + 2 * nb xs s = Module.finrank ℂ (RowModel.model s z).V := by
  have hg := reduced_form h hz hf
  refine ⟨RowModel.type _ _,RowModel.signature hg.allowed,?_⟩
  rw [RowModel.dimension hg.allowed,RowModel.dimension hz.allowed,hg.dimension,form_split h hz]

end BMSZ.Counting
