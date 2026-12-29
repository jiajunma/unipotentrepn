import CombUnipotent.Howe.CompactIntegral
import CombUnipotent.Analysis.NativeGramIntegral

/-!
# A contragredient on the compact side without a prescribed pairing

Average the squares of the finitely many coordinate functions. Their
values at the identity already separate all vectors. The result gives
a prescribed smooth dual for every compact source.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory Symplectic QuotientDual BMSZ.Analysis.Positive OpenCell
open BMSZ.Howe.CompactSource
open scoped Classical

variable {A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
  {d : A.CoverData} [CompactSpace A.G] (a : CasselmanWallach d π)

theorem coordinates_separate [FiniteDimensional ℂ E] [T2Space E] [PolynormableSpace ℂ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) :
    ∃ (J : Pairing E (Fin n → ℂ)) (s : Finset (Fin n → ℂ)),
      (Continuous fun z : E × (Fin n → ℂ) ↦ J z.1 z.2) ∧
      ∀ x : E, x ≠ 0 → ∃ v ∈ s, J x v ≠ 0 := by
  let J : Pairing E (Fin n → ℂ) := LinearMap.mk₂ ℂ
    (fun x v ↦ ∑ i, b.coord i x * v i)
    (by intros; simp only [map_add,add_mul,Finset.sum_add_distrib])
    (by intros; simp only [map_smul,smul_eq_mul,mul_assoc,Finset.mul_sum])
    (by intros; simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm])
  have hc : Continuous fun z : E × (Fin n → ℂ) ↦ J z.1 z.2 := by
    change Continuous fun z : E × (Fin n → ℂ) ↦ ∑ i, b.coord i z.1 * z.2 i
    apply continuous_finsetSum
    intro i _
    exact ((b.coord i).continuous_of_finiteDimensional.comp continuous_fst).mul
      ((continuous_apply i).comp continuous_snd)
  let s := Finset.univ.image fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℂ)
  have hs (x : E) (hx : x ≠ 0) : ∃ v ∈ s, J x v ≠ 0 := by
    have hi : ∃ i, b.coord i x ≠ 0 := by
      by_contra! h
      exact hx (b.ext_elem_iff.mpr (fun i ↦ (h i).trans (map_zero (b.coord i)).symm))
    obtain ⟨i,hi⟩ := hi
    refine ⟨Pi.single i 1,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
    change (∑ j, b.coord j x * (Pi.single i 1 : Fin n → ℂ) j) ≠ 0
    simpa only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true] using hi
  exact ⟨J,s,hc,hs⟩

include a

theorem CasselmanWallach.compact_form :
    ∃ F, UnitaryForm (fun g ↦ π g) F := by
  have := a.compact_finite
  have := a.poly
  have := a.separated
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := frechet_baire E
  obtain ⟨J,s,hc,hs⟩ := coordinates_separate (Module.finBasis ℂ E)
  obtain ⟨p,q,hp,_,h⟩ := uniform_tests a.strong hc
  have hv (v) : Continuous fun x ↦ J x v := hc.comp (continuous_id.prodMk continuous_const)
  have := A.right
  obtain ⟨F,hF⟩ := CoefficientGram.integrate (dg := A.dg) (f := fun _ ↦ 1)
    (D := 1) (q := q) J s a.strong hv (integrable_const _) hp
    (fun g x v ↦ by rw [one_mul]; exact h g x v)
  refine ⟨F,hF.unitary a.strong hv fun x hx ↦ ⟨1,?_⟩⟩
  rw [map_one]
  exact hs x hx

theorem CasselmanWallach.compact_dual :
    ∃ F, UnitaryForm (fun g ↦ π g) F ∧
      Contragredient d π (conjugateAction π) (conjugatePair F) := by
  obtain ⟨F,h⟩ := a.compact_form
  exact ⟨F,h,a.unitary_dual h⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
