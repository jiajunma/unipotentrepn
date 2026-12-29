import CombUnipotent.CountingProof.SplitUnitary
import CombUnipotent.CountingProof.SplitStable
import CombUnipotent.CountingProof.WeightCoset
import CombUnipotent.Orbit.TopChange

/-! # Split standard spaces in Counting Definition 6.7

We use all ten labels of §6.1. A basis represents a normalized top wedge,
with equality of wedges tested by all alternating forms. In dimension zero
the empty basis represents 1. No extra flag or ambient parity is required.
-/

noncomputable section

universe u

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis BMSZ.TypeA.Induction Module Roots
open scoped ComplexConjugate

variable {s : Kind} {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- The successive pairs in (6.5), including the factor i on the first vector. -/
def PairedList (J : V →ₗ⋆[ℂ] V) {m : ℕ} (b : Fin m → V) : Prop :=
  Even m ∧ ∀ (i : ℕ) (hi : 2 * i + 1 < m),
    ∃ x, b ⟨2 * i, by omega⟩ = Complex.I • x ∧ b ⟨2 * i + 1, hi⟩ = J x

/-- An orientation representative in (6.4)–(6.6). The second list in the
top pairing is reversed, as required in the correction to §6.1. -/
structure Volume [FiniteDimensional ℂ V] (A : FormSpace s V) (m : ℕ) where
  basis : Basis (Fin m) ℂ V
  unit : Orientation.top (Orientation.gram A.space basis) = 1
  paired : s = .Dstar → PairedList A.J basis

/-- The six classical labels retain an orientation precisely in the
symmetric cases. Both real orthogonal labels allow either dimensional parity. -/
structure ClassicalData (s : Kind) (V : Type u) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] extends FormSpace s V where
  orientation : orthogonal s → Σ m, Volume toFormSpace m

/-- The two general linear cases, with no bilinear form. -/
structure LinearData (q : Bool) (V : Type u) [AddCommGroup V] [Module ℂ V] where
  J : V →ₗ⋆[ℂ] V
  square : JSquare q J

/-- Both unitary labels have this same underlying structure. -/
structure UnitaryData (V : Type u) [AddCommGroup V] [Module ℂ V] where
  form : Hermitian V
  regular : Isometry.Regular form

variable [FiniteDimensional ℂ V]

/-- The [⋆]-spaces of Counting §6.1, indexed by the original label. -/
def Space (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Family → Type u
  | .AR => LinearData false V
  | .AH => LinearData true V
  | .A | .cover => UnitaryData V
  | .classical s => ClassicalData s V

/-- The three clauses of Definition 6.7. -/
def Split : (f : Family) → Space V f → Prop
  | .AR | .AH => fun _ ↦ True
  | .A => fun A ↦ HermitianSplit A.form
  | .cover => fun A ↦ HermitianSplit A.form
  | .classical _ => fun A ↦ A.toFormSpace.Split

/-- Signature and dimension tests. No determinant character or sheet of
a covering group is involved. -/
def SplitTest : (f : Family) → Space V f → Prop
  | .AR | .AH | .classical .C | .classical .M => fun _ ↦ True
  | .A => fun A ↦ (A.form.indices ⊤).1 = (A.form.indices ⊤).2
  | .cover => fun A ↦ (A.form.indices ⊤).1 = (A.form.indices ⊤).2
  | .classical .Dstar => fun _ ↦ 4 ∣ finrank ℂ V
  | .classical _ => fun A ↦
    (A.toFormSpace.form.indices ⊤).1 = (A.toFormSpace.form.indices ⊤).2

/-- A test for splitness on the given structures, including every
orientation satisfying the corrected top pairing. -/
theorem split_iff_test (f : Family) (A : Space V f) : Split f A ↔ SplitTest f A := by
  cases f with
  | AR | AH => rfl
  | A | cover => exact hermitianSplit_iff A.regular
  | classical s =>
    cases s with
    | C => exact iff_true_intro (Or.inl rfl)
    | M => exact iff_true_intro (Or.inr (Or.inl rfl))
    | Dstar => exact A.toFormSpace.dstar_iff
    | B | D | Cstar => simpa [Split, SplitTest] using A.toFormSpace.split_iff

theorem split_zero (f : Family) (A : Space V f) (hd : finrank ℂ V = 0) : Split f A := by
  have hu (Q : Hermitian V) : HermitianSplit Q :=
    ⟨⊥, bot_le, by simp [hd]⟩
  cases f with
  | AR | AH => trivial
  | A | cover => exact hu A.form
  | classical s => exact A.toFormSpace.split_of_zero hd

end BMSZ.Counting.Standard
