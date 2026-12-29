import CombUnipotent.Symmetric.MarkedLinearOrbit

/-! # The matrix orbit sums for Counting 7.1 and 7.2 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.LinearParameter
open Module Standard Roots

variable {n p : ℕ} {q : Bool} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {X : LinearData q W} {κ : Prop} {w : Fin n → ℤ} (hw : Coset p w)
  (r : Index q n → LinearParameter X κ w)

def orbitSum :=
  inducedSum (U := linearRange q) (fun c ↦ (r c).stabilizerAt hw) (fun c ↦ (r c).stabilizerSign hw)

theorem orbitSum_standard (hr : Represents (linearRange q) (fun c ↦ (r c).tag)) :
    (table (linearRange q) false).Standard (orbitSum hw r) :=
  inducedSum_standard false _ _ hr (fun c ↦ (r c).stabilizerAt_eq hw)
    (fun c ↦ (r c).stabilizerSign_eq hw)

theorem orbitSum_iso (hr : Represents (linearRange q) (fun c ↦ (r c).tag)) :
    Nonempty ((orbitSum hw r).Equiv (orbitRep (linearRange q) false)) :=
  inducedSum_iso false _ _ hr (fun c ↦ (r c).stabilizerAt_eq hw)
    (fun c ↦ (r c).stabilizerSign_eq hw)

theorem orbitSum_independent (s : Index q n → LinearParameter X κ w)
    (hr : Represents (linearRange q) (fun c ↦ (r c).tag))
    (hs : Represents (linearRange q) (fun c ↦ (s c).tag)) :
    Nonempty ((orbitSum hw r).Equiv (orbitSum hw s)) :=
  CrossAction.char_iff.mp ((CrossAction.char_iff.mpr (orbitSum_iso hw r hr)).trans
    (CrossAction.char_iff.mpr (orbitSum_iso hw s hs)).symm)

theorem real_sum {X : LinearData false W} (r : Index false n → LinearParameter X κ w)
    (hr : Represents (linearRange false) (fun c ↦ (r c).tag)) :
    Nonempty ((orbitSum hw r).Equiv (Cartans.real n).rep) :=
  (realCharts n).iso (orbitSum_standard hw r hr)

theorem quaternionic_sum {t : ℕ} {X : LinearData true W} {w : Fin (2 * t) → ℤ} (hw : Coset p w)
    (r : Index true (2 * t) → LinearParameter X κ w)
    (hr : Represents (linearRange true) (fun c ↦ (r c).tag)) :
    Nonempty ((orbitSum hw r).Equiv (Cartans.paired t true).rep) :=
  (pairedCharts t false).iso (orbitSum_standard hw r hr)

variable [FiniteDimensional ℂ W]

theorem real_formula (X : LinearData false W) (κ : Prop) (hn : finrank ℂ W = n) :
    ∃ r : Index false n → LinearParameter X κ w,
      Represents (linearRange false) (fun c ↦ (r c).tag) ∧
      Nonempty ((orbitSum hw r).Equiv (Cartans.real n).rep) := by
  obtain ⟨r, hr⟩ := representatives hw hn X κ
  exact ⟨r, hr, real_sum hw r hr⟩

theorem quaternionic_formula {t : ℕ} {w : Fin (2 * t) → ℤ} (hw : Coset p w)
    (X : LinearData true W) (κ : Prop) (hn : finrank ℂ W = 2 * t) :
    ∃ r : Index true (2 * t) → LinearParameter X κ w,
      Represents (linearRange true) (fun c ↦ (r c).tag) ∧
      Nonempty ((orbitSum hw r).Equiv (Cartans.paired t true).rep) := by
  obtain ⟨r, hr⟩ := representatives hw hn X κ
  exact ⟨r, hr, quaternionic_sum hw r hr⟩

end BMSZ.Counting.Symmetric.Marked.LinearParameter
