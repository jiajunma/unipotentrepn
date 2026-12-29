import CombUnipotent.Howe.OneBoth

/-!
# A scalar lift as an isotypic space of the oscillator

Precomposing the quotient by the tensor with 1 gives a canonical
retraction. The equivariant section is obtained by compact averaging.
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
open BMSZ.Howe.SmoothTower Symplectic.Two


local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

open Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair (unit unit_pure)
variable [CompactSpace A.G] {ρ : A.G →* (ℂ →L[ℂ] ℂ)} {χ : A.G → ℂ}

omit [CompactSpace A.G] in
theorem scalar_target (g : S.G) (z : CompletedTensor ℂ (Model P.dim)) :
    unit _ ((Symplectic.target P.ω).onTensor ℂ g z) =
      (Symplectic.target P.ω).act g (unit _ z) := by
  have he : z = pureTensor (1 : ℂ) (unit (Model P.dim) z) := by
    apply (unit (Model P.dim)).injective
    rw [unit_pure,one_smul]
  rw [he,Positive.Target.onTensor_pure,unit_pure,unit_pure,one_smul,one_smul]

theorem scalar_split (a : CasselmanWallach P.source ρ) (hχ : ∀ g, ρ g 1 = χ g) :
    ∃ j : LiftSpace P.ω ρ →L[ℂ] Model P.dim,
      (∀ y, (differences P.ω ρ).mkQ (pureTensor (1 : ℂ) (j y)) = y) ∧
      Set.range j = {u | ∀ k, χ k • P.sourceOperators k u = u} ∧
      ∀ g y, j (full P.ω ρ g y) = (Symplectic.target P.ω).act g (j y) := by
  obtain ⟨i,hi,hr,he,_⟩ := P.compact_split a A.dg
  let f := unit (Model P.dim)
  refine ⟨f.toContinuousLinearMap.comp i,fun y ↦ ?_,?_,fun g y ↦ ?_⟩
  · have h : pureTensor (1 : ℂ) (f (i y)) = i y := by
      apply f.injective
      rw [unit_pure,one_smul]
    exact (congrArg (differences P.ω ρ).mkQ h).trans (hi y)
  · ext u
    change (∃ y, f (i y) = u) ↔ ∀ k, χ k • P.sourceOperators k u = u
    constructor
    · rintro ⟨y,rfl⟩ k
      have hy : ∀ k, P.diagonalSource ρ k (i y) = i y :=
        show i y ∈ {z | ∀ k, P.diagonalSource ρ k z = z} by rw [← hr]; exact Set.mem_range_self y
      exact (P.scalar_diagonal hχ k (i y)).symm.trans (congrArg f (hy k))
    intro hu
    have hv : f.symm u ∈ Set.range i := by
      rw [hr]
      intro k
      apply f.injective
      rw [P.scalar_diagonal hχ]
      simp only [f,ContinuousLinearEquiv.apply_symm_apply]
      exact hu k
    obtain ⟨y,hy⟩ := hv
    exact ⟨y,by rw [hy,f.apply_symm_apply]⟩
  · change f (i _) = _
    rw [he]
    exact P.scalar_target g _

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
