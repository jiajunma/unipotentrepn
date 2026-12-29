import CombUnipotent.Howe.CompactRow

/-!
# A nonvanishing test for smooth lifts out of compact groups

For a line the tensor unit identifies the invariant space with
a character subspace inside the original Schwartz functions.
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

open Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair (unit unit_pure)

variable [CompactSpace A.G]

theorem compact_nonzero_iff (a : CasselmanWallach P.source π) :
    Nontrivial (LiftSpace P.ω π) ↔ ∃ z ≠ 0, ∀ g, P.diagonalSource π g z = z := by
  obtain ⟨j,hj,hr,_⟩ := P.compact_split a A.dg
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_ne (0 : LiftSpace P.ω π)
    refine ⟨j x,fun e ↦ hx (hj.injective (e.trans (map_zero j).symm)),?_⟩
    exact (show j x ∈ {z | ∀ g, P.diagonalSource π g z = z} by
      rw [← hr]; exact Set.mem_range_self x)
  rintro ⟨z,hz,h⟩
  obtain ⟨x,rfl⟩ := show z ∈ Set.range j by rw [hr]; exact h
  exact ⟨x,0,fun e ↦ hz (by rw [e,map_zero])⟩

variable {ρ : A.G →* (ℂ →L[ℂ] ℂ)} {χ : A.G → ℂ}

omit [CompactSpace A.G] in
theorem scalar_diagonal (hχ : ∀ g, ρ g 1 = χ g) (g : A.G)
    (z : CompletedTensor ℂ (Model P.dim)) :
    unit _ (P.diagonalSource ρ g z) = χ g • P.sourceOperators g (unit _ z) := by
  have he : z = pureTensor (1 : ℂ) (unit (Model P.dim) z) := by
    apply (unit (Model P.dim)).injective
    rw [unit_pure,one_smul]
  rw [he,diagonal_pure,hχ,unit_pure,unit_pure,one_smul]
  rfl

theorem line_nonzero_iff (a : CasselmanWallach P.source ρ) (hχ : ∀ g, ρ g 1 = χ g) :
    Nontrivial (LiftSpace P.ω ρ) ↔ ∃ u ≠ 0, ∀ g, χ g • P.sourceOperators g u = u := by
  rw [P.compact_nonzero_iff a]
  let e := unit (Model P.dim)
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨e z,fun he ↦ hz (e.injective (he.trans (map_zero e).symm)),fun g ↦
      (P.scalar_diagonal hχ g z).symm.trans (congrArg e (h g))⟩
  rintro ⟨u,hu,h⟩
  obtain ⟨z,rfl⟩ := e.surjective u
  exact ⟨z,fun he ↦ hu (by rw [he,map_zero]),fun g ↦
    e.injective ((P.scalar_diagonal hχ g z).trans (h g))⟩

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
