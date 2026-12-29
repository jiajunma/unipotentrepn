import CombUnipotent.Howe.CompactEntries

/-!
# Cancellation of the source covering sign

A matrix coefficient times the vacuum character is constant
on the fibres of the defining representation. Its polynomial
moments detect the value at the identity.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.SectionTen.Moment BMSZ.Howe
open Fock Fock.Schrodinger MvPolynomial Module
open scoped Classical ComplexConjugate
namespace CompactOccurrence

variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
  (P : SchrödingerPair S A)
variable (hπ : Genuine A.native.defining π) {χ : A.G →* ℂ}
  (hs : ∀ g, A.native.defining.data.rep g = 1 → g ≠ 1 → χ g = -1)

include P in
theorem kernel_metaplectic {g : A.G} (hg : A.native.defining.data.rep g = 1)
    (hn : g ≠ 1) : A.sig.kind = .M := by
  by_contra h
  apply hn
  apply P.source.linear h
  apply A.matrix.rep.injective
  exact hg.trans (map_one A.native.defining.data.rep).symm

include P hπ hs

theorem factors (x : E) (L : E →L[ℂ] ℂ) :
    Function.FactorsThrough (fun g ↦ χ g * L (π g x)) (entries A) := by
  intro k l h
  have he := entries_determine A h
  have hu : A.native.defining.data.rep (k*l⁻¹) = 1 := by
    rw [map_mul,map_inv,he,mul_inv_cancel]
  by_cases e : k*l⁻¹ = 1
  · rw [mul_inv_eq_one.mp e]
  have hx : π k x = -π l x := by
    calc
      π k x = π (k*l⁻¹) (π l x) := by
        change _ = (π (k*l⁻¹) * π l) x
        rw [← map_mul,inv_mul_cancel_right]
      _ = -π l x := hπ (kernel_metaplectic P hu e) _ hu e _
  have hy : χ k = -χ l := calc
    χ k = χ (k*l⁻¹) * χ l := by rw [← map_mul,inv_mul_cancel_right]
    _ = _ := by rw [hs _ hu e,neg_one_mul]
  change χ k * L (π k x) = χ l * L (π l x)
  rw [hx,hy,map_neg,neg_mul_neg]

end CompactOccurrence
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
