import CombUnipotent.Theory.MixedBoundFilteredSymbol

/-! # Noetherianity by recovery of a left ideal from leading terms -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]
variable (B : Filtered R)


def graded_ideal (I : Submodule R R) : Submodule (Poly B.V) (filtration B).Gr where
  toAddSubmonoid := (firstTerms (filtration B) (I.restrictScalars ℂ)).toAddSubmonoid
  smul_mem' := fun p z hz ↦ polynomial_stable
    (F := filtration B) (S := I.restrictScalars ℂ)
    (fun a _ hx ↦ I.smul_mem ((coordinates B).choose a).val hx) p z hz

theorem graded_strict : StrictMono (graded_ideal B) := by
  intro I J h
  have hi : I.restrictScalars ℂ ≤ J.restrictScalars ℂ := h.le
  refine lt_of_le_not_ge (firstTerms_le (F := filtration B) hi) ?_
  intro hh
  apply h.not_ge
  intro x hx
  obtain ⟨n,hn⟩ := exhaustive B x
  exact recover (F := filtration B) hi hh (n+1) hn hx

include B in
theorem noetherian : IsNoetherianRing R := by
  have : WellFoundedGT (Submodule (Poly B.V) (filtration B).Gr) :=
    isNoetherian_iff.mp (symbol_noetherian B)
  exact isNoetherian_iff.mpr (graded_strict B).wellFoundedGT

end BMSZ.Theory.MixedBound
