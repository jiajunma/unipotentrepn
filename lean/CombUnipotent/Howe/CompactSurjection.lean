import CombUnipotent.Howe.CompactMoment
import CombUnipotent.Howe.CompactFock
import CombUnipotent.Howe.CompactSourceUnitary

/-!
# Nonzero pure classes from a surjection in the polarization

One Fock vector works simultaneously for all source vectors.
Scalar reconstruction gives a continuous linear left inverse
for the column into the full quotient.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.SectionTen.Moment BMSZ.Howe
open Fock Fock.Schrodinger MvPolynomial Module
open scoped Classical ComplexConjugate
open BMSZ.Howe.CompactSource
open Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair (multiply multiply_pure)
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

namespace SchrödingerPair
variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
  (P : SchrödingerPair S A)
variable [CompactSpace A.G] (hπ : Genuine A.native.defining π)
  (hs : ∃ T ∈ S.space.polarization A.space, Function.Surjective T)

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable (a : CasselmanWallach P.source π)

include a hs hπ

theorem compact_reconstruction :
    ∃ u : Model P.dim, ∀ L : E →L[ℂ] ℂ, ∃ H : LiftSpace P.ω π →L[ℂ] ℂ,
      ∀ x, H ((differences P.ω π).mkQ (pureTensor x u)) = L x := by
  have := a.poly
  have := a.separated
  obtain ⟨χ,hc,hχ,h⟩ := CompactOccurrence.fock_test P hs
  obtain ⟨p,hp⟩ := CompactOccurrence.identity_moment P hπ hχ a hc A.dg
  obtain ⟨u,M,hM⟩ := h p
  obtain ⟨j,_,_,_,hj⟩ := P.compact_split a A.dg
  refine ⟨u,fun L ↦ ?_⟩
  let B : CompletedTensor E (Model P.dim) →L[ℂ] ℂ :=
    M.comp ((multiply (Model P.dim)).comp
      (CompletedTensor.map L (ContinuousLinearMap.id ℂ _)))
  refine ⟨(A.dg.real Set.univ : ℂ) • (B.comp j),fun x ↦ ?_⟩
  have hb (g) : B (P.diagonalSource π g (pureTensor x u)) =
      eval (CompactOccurrence.entries A g) p * (χ g * L (π g x)) := by
    rw [diagonal_pure]
    change M (multiply (Model P.dim) (CompletedTensor.map L (ContinuousLinearMap.id ℂ _)
      (pureTensor (π g x) (P.sourceOperators g u)))) = _
    rw [CompletedTensor.map_pure,multiply_pure,ContinuousLinearMap.id_apply,map_smul,hM,smul_eq_mul]
    ring
  have ht := hj (pureTensor x u) B
  simp only [hb] at ht
  exact ht.symm.trans (hp x L)

theorem compact_surjective_column :
    ∃ (u : Model P.dim) (R : LiftSpace P.ω π →L[ℂ] E),
      ∀ x, R ((differences P.ω π).mkQ (pureTensor x u)) = x := by
  have := a.poly
  have := a.separated
  have := a.compact_finite
  let b := Module.finBasis ℂ E
  obtain ⟨u,h⟩ := P.compact_reconstruction hπ hs a
  let L := fun i ↦ (⟨b.coord i,(b.coord i).continuous_of_finiteDimensional⟩ : E →L[ℂ] ℂ)
  choose H hH using fun i ↦ h (L i)
  refine ⟨u,∑ i, (H i).smulRight (b i),fun x ↦ ?_⟩
  change (∑ i, (H i).smulRight (b i)).toLinearMap
    ((differences P.ω π).mkQ (pureTensor x u)) = _
  rw [ContinuousLinearMap.toLinearMap_sum,LinearMap.sum_apply]
  refine (Finset.sum_congr rfl (fun i _ ↦ ?_)).trans (b.sum_repr x)
  exact congrArg (fun c : ℂ ↦ c • b i) (hH i x)

theorem compact_surjective_pure {x : E} (hx : x ≠ 0) :
    ∃ u : Model P.dim, (differences P.ω π).mkQ (pureTensor x u) ≠ 0 := by
  obtain ⟨u,R,hR⟩ := P.compact_surjective_column hπ hs a
  exact ⟨u,fun h ↦ hx ((hR x).symm.trans ((congrArg R h).trans (map_zero _)))⟩

theorem compact_surjective_nonzero [Nontrivial E] : Nontrivial (LiftSpace P.ω π) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  obtain ⟨u,hu⟩ := P.compact_surjective_pure hπ hs a hx
  exact ⟨_,_,hu⟩

theorem compact_surjective_simple [Nontrivial E]
    (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) : (P.fullObject π).Simple := by
  have := P.compact_surjective_nonzero hπ hs a
  have := a.poly
  have := a.separated
  exact P.compact_simple a s

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
