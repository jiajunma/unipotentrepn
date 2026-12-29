import CombUnipotent.Howe.CompactEvaluation
import CombUnipotent.Analysis.NativePolynomialModel

/-!
# The compact source test in the normalized Fock model

Use one point in the polarization at which the map to the source
is onto. Each polynomial in matrix coordinates is then a coefficient
of the oscillator, up to its common vacuum character.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.SectionTen.Moment BMSZ.Howe
open Fock Fock.Schrodinger MvPolynomial Module
open scoped Classical ComplexConjugate
attribute [local instance] Two.model_poly

namespace CompactOccurrence
variable {S A : ClassicalGroup} (P : SchrödingerPair S A) [CompactSpace A.G]

def sectionK (A : ClassicalGroup) [CompactSpace A.G] : A.G →* A.native.K where
  toFun g := ⟨g,compact_mem_maximal A g⟩
  map_mul' _ _ := rfl
  map_one' := rfl

theorem sectionK_continuous : Continuous (sectionK A) :=
  continuous_id.subtype_mk (compact_mem_maximal A)

theorem fock_test (hs : ∃ T ∈ S.space.polarization A.space, Function.Surjective T) :
    ∃ χ : A.G →* ℂ, Continuous χ ∧
      (∀ g, A.native.defining.data.rep g = 1 → g ≠ 1 → χ g = -1) ∧
      ∀ p : Pol (Module.Dual ℂ (Module.End ℂ A.V)),
      ∃ (u : Model P.dim) (L : Model P.dim →L[ℂ] ℂ), ∀ g,
        L (P.sourceOperators g u) = χ g * eval (entries A g) p := by
  obtain ⟨ι,_,α,β,R,φ,C,ho,hi,_,h1,hφ⟩ := P.polynomial_model
  obtain ⟨χ,r,hc,he,q,hq,hβ⟩ :=
    P.compact_source (LinearMap.ker_eq_bot.mpr C.injective) ho hi h1 hφ
  obtain ⟨T,hT,ht⟩ := hs
  obtain ⟨z,rfl⟩ := (show T ∈ LinearMap.range β by rw [ho]; exact hT)
  refine ⟨χ.comp (sectionK A),hc.comp sectionK_continuous,?_,?_⟩
  · intro g hg hn
    let k := sectionK A g
    have hr : r.op k 1 = 1 := by
      apply MvPolynomial.funext
      intro x
      rw [hq,map_one,map_one]
    have hnz : φ 1 ≠ 0 := fun e ↦ one_ne_zero (hi (e.trans (map_zero _).symm))
    have hv : P.sourceOperators g (φ 1) = χ k • φ 1 := (he k 1).trans (by rw [hr])
    rw [P.source_genuine (kernel_metaplectic P hg hn) g hg hn] at hv
    exact smul_left_injective ℂ hnz (hv.symm.trans (neg_one_smul ℂ _).symm)
  intro p
  have hp (g : A.G) (w : ι → ℂ) :
      β (q (sectionK A g) w) = (A.native.defining.data.rep g⁻¹).val.toLinearMap.comp (β w) := by
    rw [hβ,map_inv]
    rfl
  obtain ⟨u,hu⟩ := polynomial_orbit (S := S) (A := A) (fun g ↦ q (sectionK A g)) hp ht p
  have := separating (X := Model P.dim)
  obtain ⟨L,hL⟩ := orbit_functional hi (r.finite u) z
  refine ⟨φ u,L,fun g ↦ ?_⟩
  change L (rightAction P.ω (sectionK A g).val (φ u)) = χ (sectionK A g) * _
  rw [he,map_smul,hL,hq,hu,smul_eq_mul]

end CompactOccurrence
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
