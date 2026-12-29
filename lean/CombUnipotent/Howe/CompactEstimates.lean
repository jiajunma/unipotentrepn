import CombUnipotent.Howe.CompactSourceKernel
import CombUnipotent.Analysis.OpenCellFrechetBilinear

/-!
# Uniform seminorm bounds over the compact source

The orbit of every vector is compact. Banach–Steinhaus therefore
bounds the matrix coefficients by a single product of continuous
seminorms. This applies to both the given action and the oscillator.
-/

noncomputable section
namespace BMSZ.Howe.CompactSource
open Analysis Analysis.Symplectic

variable {K E F : Type} [Group K] [TopologicalSpace K] [CompactSpace K]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [BaireSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [PolynormableSpace ℂ F]
  {J : Pairing E F} {T : K →* (E →L[ℂ] E)}

theorem uniform_tests (a : ∀ x, Continuous fun k ↦ T k x)
    (c : Continuous fun z : E × F ↦ J z.1 z.2) :
    ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F), Continuous p ∧ Continuous q ∧
      CoeffBound (coefficients T J) p q (fun _ ↦ 1) := by
  obtain ⟨p,q,hp,hq,h⟩ := OpenCell.Frechet.pairing_seminorms c
  let r := fun k ↦ p.comp (T k).toLinearMap
  have hb : BddAbove (Set.range r) := by
    rw [Seminorm.bddAbove_range_iff]
    exact fun x ↦ (isCompact_range (hp.comp (a x))).bddAbove
  refine ⟨⨆ k, r k,q,?_,hq,?_⟩
  · rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup r (fun k ↦ hp.comp (T k).continuous) hb
  intro k x v
  rw [mul_one]
  exact (h (T k x) v).trans (mul_le_mul_of_nonneg_right ((le_ciSup hb k) x)
    (apply_nonneg _ _))

end BMSZ.Howe.CompactSource

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual StarExact.Decay
open scoped Classical ComplexConjugate
open BMSZ.Howe.CompactSource
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

namespace SchrödingerPair
variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
variable (P : SchrödingerPair S A)
open OpenCell OpenCell.Frechet

variable [CompactSpace A.G]

theorem oscillator_tests :
    ∃ (p q : Seminorm ℂ (Model P.dim)), Continuous p ∧ Continuous q ∧
      CoeffBound (fun g : A.G ↦ P.ω.coeff (1,g)) p q (fun _ ↦ 1) := by
  have := frechet_baire (Model P.dim)
  have hu : Continuous fun z : Model P.dim × Model P.dim ↦ P.ω.coeff 1 z.1 z.2 := by
    change Continuous fun z : Model P.dim × Model P.dim ↦
      Heisenberg.pairing ((P.ω.atPoint 1).op z.1) (bar z.2)
    simp only [P.ω.one,pairing_wave]
    exact (wave_cont.comp (by fun_prop : Continuous fun z : Model P.dim × Model P.dim ↦ bar z.2)).inner
      (wave_cont.comp continuous_fst)
  obtain ⟨p,q,hp,hq,h⟩ := uniform_tests (T := P.sourceOperators)
    (fun x ↦ (P.ω.strong x).comp (continuous_const.prodMk continuous_id)) hu
  refine ⟨p,q,hp,hq,fun g x v ↦ ?_⟩
  have u := h g x v
  change ‖Heisenberg.pairing ((P.ω.atPoint 1).op (P.sourceOperators g x)) (bar v)‖ ≤ _ at u
  rw [P.ω.one] at u
  exact u

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
