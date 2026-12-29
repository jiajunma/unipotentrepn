import CombUnipotent.Howe.CompactExpansion
import CombUnipotent.Howe.CompactSplitting
import CombUnipotent.Howe.Grades

/-!
# The compact splitting on the normalized Schrödinger pair

We take the source action on the first factor of the completed tensor
and the given right oscillator action on the second. The splitting is
equivariant for the commuting target action.
-/

noncomputable section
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

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

def diagonalSource (π : A.G →* (E →L[ℂ] E)) :
    A.G →* (CompletedTensor E (Model P.dim) →L[ℂ] CompletedTensor E (Model P.dim)) where
  toFun k := CompletedTensor.map (π k) (P.sourceOperators k)
  map_one' := by rw [map_one,map_one]; exact CompletedTensor.map_id
  map_mul' k l := by
    rw [map_mul,map_mul]
    exact CompletedTensor.map_comp (π k) (P.sourceOperators k) (π l) (P.sourceOperators l)

theorem diagonal_pure (k : A.G) (x : E) (u : Model P.dim) :
    P.diagonalSource π k (pureTensor x u) =
      pureTensor (π k x) ((P.ω.atPoint (1,k)).op u) :=
  CompletedTensor.map_pure _ _ _ _

theorem diagonal_commutes (g : S.G) (k) (u : CompletedTensor E (Model P.dim)) :
    (Symplectic.target P.ω).onTensor E g (P.diagonalSource π k u) =
      P.diagonalSource π k ((Symplectic.target P.ω).onTensor E g u) :=
  (Symplectic.target P.ω).commuting π (Symplectic.source P.ω) (commutes P.ω) g k u

variable [CompactSpace A.G] (a : CasselmanWallach P.source π)
include a

theorem diagonal_strong (z : CompletedTensor E (Model P.dim)) :
    Continuous fun k ↦ P.diagonalSource π k z := by
  have := a.compact_finite
  have := a.separated
  have := a.poly
  exact tensor_continuous (fun g ↦ π g) (fun g ↦ P.sourceOperators g) a.strong
    (fun u ↦ (P.ω.strong u).comp (continuous_const.prodMk continuous_id)) z

theorem compact_split (dg : Measure A.G) [dg.IsHaarMeasure] :
    ∃ j : LiftSpace P.ω π →L[ℂ] CompletedTensor E (Model P.dim),
      Function.RightInverse j (differences P.ω π).mkQ ∧
      Set.range j = {x | ∀ k, P.diagonalSource π k x = x} ∧
      (∀ g x, j (full P.ω π g x) = (Symplectic.target P.ω).onTensor E g (j x)) ∧
      ∀ z (L : CompletedTensor E (Model P.dim) →L[ℂ] ℂ),
        (∫ k, L (P.diagonalSource π k z) ∂dg) =
          (dg.real Set.univ : ℂ) • L (j ((differences P.ω π).mkQ z)) := by
  have := A.native.inv dg
  have : dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self dg]; infer_instance
  have := a.count
  have := a.poly
  let j := split dg (r := P.diagonalSource π) (P.diagonal_strong a)
  have hj := right_inverse dg (r := P.diagonalSource π) (P.diagonal_strong a)
  have hj' := range_split dg (r := P.diagonalSource π) (P.diagonal_strong a)
  have he := mean_eval dg (r := P.diagonalSource π) (P.diagonal_strong a)
  refine ⟨j,hj,hj',?_,he⟩
  intro g x
  obtain ⟨z,rfl⟩ := (differences P.ω π).mkQ_surjective x
  exact (mean_comm dg (r := P.diagonalSource π) (P.diagonal_strong a) ((Symplectic.target P.ω).onTensor E g)
    (P.diagonal_commutes g) z).symm

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
