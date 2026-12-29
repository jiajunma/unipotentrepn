import CombUnipotent.Howe.CompactVacuum

/-!
# A nonzero fixed pure tensor survives in the compact quotient
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.SectionTen.Moment BMSZ.Howe
open Fock Fock.Schrodinger MvPolynomial Module
open scoped Classical ComplexConjugate
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

namespace SchrödingerPair
variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
  (P : SchrödingerPair S A)

open BMSZ.Howe.CompactSource
open BMSZ.Howe.SmoothTower

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable [CompactSpace A.G] (a : CasselmanWallach P.source π)

include a in
theorem compact_fixed_pure {x : E} {u : Model P.dim} (hx : x ≠ 0) (hu : u ≠ 0)
    (hf : ∀ g, P.diagonalSource π g (pureTensor x u) = pureTensor x u) :
    (differences P.ω π).mkQ (pureTensor x u) ≠ 0 := by
  have := a.poly
  have := a.separated
  have := a.compact_finite
  obtain ⟨j,hj,hr,_⟩ := P.compact_split a A.dg
  obtain ⟨y,hy⟩ := show pureTensor x u ∈ Set.range j by rw [hr]; exact hf
  intro hz
  rw [← hy,hj y] at hz
  rw [hz,map_zero] at hy
  let b := Module.finBasis ℂ E
  apply hx
  apply b.repr.injective
  ext i
  have h := congrArg (atIndex b i) hy.symm
  rw [index_pure,map_zero] at h
  rw [map_zero,zero_apply]
  exact (smul_eq_zero.mp h).resolve_right hu

include a in
theorem compact_vacuum_pure (h : ¬Two.unitaryGrade A.sig.kind)
    {x : E} (hx : x ≠ 0) (hf : ∀ g, π g x = x) :
    (differences P.ω π).mkQ (pureTensor x (Vacuum.vector P.dim)) ≠ 0 := by
  apply P.compact_fixed_pure a hx (vector_nonzero _)
  intro g
  rw [diagonal_pure,hf]
  exact congrArg (pureTensor x) (source_vacuum_fixed P h g)

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (b : Contragredient P.source π σ J)

include b in
theorem compact_vacuum_integral (h : ¬Two.unitaryGrade A.sig.kind)
    {x : E} (hx : x ≠ 0) (hf : ∀ g, π g x = x) :
    I.form.ker.mkQ (pureTensor x (Vacuum.vector P.dim)) ≠ 0 := by
  rw [compact_kernel I b]
  exact P.compact_vacuum_pure b.left h hx hf

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
