import CombUnipotent.Howe.CompactFamily
import CombUnipotent.Howe.CompactSourceKernel
import CombUnipotent.Howe.Consequences

/-!
# Unitarity and simplicity with a compact source

A basis of the source supplies a finite separating family of maps
on the split lift. Each map takes values in the Hilbert realization
of the oscillator. Invariance only uses the target action.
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

open Theory Theory.InducedUnitary UnitaryLift
open scoped InnerProductSpace

variable [PolynormableSpace ℂ E] [T2Space E]

theorem target_coordinate [FiniteDimensional ℂ E] {ι : Type} (b : Module.Basis ι ℂ E)
    (i : ι) (g : S.G) (x : CompletedTensor E (Model P.dim)) :
    atIndex b i ((Symplectic.target P.ω).onTensor E g x) =
      (Symplectic.target P.ω).act g (atIndex b i x) := by
  suffices h : (atIndex b i).comp ((Symplectic.target P.ω).onTensor E g) =
      ((Symplectic.target P.ω).act g).comp (atIndex b i) from DFunLike.congr_fun h x
  apply CompletedTensor.ext
  intro v w
  rw [ContinuousLinearMap.comp_apply,Positive.Target.onTensor_pure,ContinuousLinearMap.comp_apply,
    index_pure,index_pure,map_smul]

variable [CompactSpace A.G] (a : CasselmanWallach P.source π)
include a

theorem compact_unitary : Unitarizable (P.fullObject π) := by
  have := a.compact_finite
  let b := Module.finBasis ℂ E
  let dg := Measure.haar (G := A.G)
  obtain ⟨j,hj,_,he,_⟩ := P.compact_split a dg
  let W : Model P.dim →L[ℂ] Hilbert P.dim := ⟨wave,wave_cont⟩
  let r (i) := W.comp ((atIndex b i).comp j)
  apply family_unitary (X := P.fullObject π) r
  · intro i g x y
    change LiftSpace P.ω π at x y
    change ⟪wave (atIndex b i (j (full P.ω π g x))),wave (atIndex b i (j (full P.ω π g y)))⟫_ℂ =
      ⟪wave (atIndex b i (j x)),wave (atIndex b i (j y))⟫_ℂ
    erw [he g x,he g y,target_coordinate,target_coordinate,← pairing_wave,← pairing_wave]
    exact (P.ω.atPoint (g,1)).iso _ _
  · intro x hx
    change LiftSpace P.ω π at x
    apply hj.injective
    apply expansion_injective b
    intro i
    erw [map_zero j,map_zero]
    exact wave_injective ((hx i).trans (map_zero wave).symm)

theorem compact_simple [Nontrivial E]
    (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))
    [Nontrivial (LiftSpace P.ω π)] : (P.fullObject π).Simple := by
  obtain ⟨Q,hc,hp,hu⟩ := P.compact_unitary a
  exact ⟨inferInstanceAs (Nontrivial (LiftSpace P.ω π)),
    (P.full_casselmanWallach a).positive_simple (P.full_kernel a s)
      (reversed_unitary (X := P.fullObject π) hc hp hu)⟩

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
