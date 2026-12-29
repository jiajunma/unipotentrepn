import CombUnipotent.Analysis.NativeRallisSourceSmall

/-! # The smooth embedding lemma on all native classical groups -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Directional Symplectic
variable {A : ClassicalGroup} {d : A.CoverData}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  [PolynormableSpace ℂ H] [T2Space H] [FirstCountableTopology H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}

open OpenCell.Closure
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {F : Type} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [T2Space F] [FirstCountableTopology F] [CompleteSpace F]
  {ρ : A.G →* (F →L[ℂ] F)} {C : Pairing F H}

/-- Lemma 7.8 for the native classical groups, including the linear and metaplectic
covers. The large action needs no admissibility, growth or length assumption. -/
theorem lemma_7_8 (a : Contragredient d π σ B)
    (hc : QuotientDual.Paired (⇑ρ) (⇑σ) C)
    (φ : E →L[ℂ] F) (hφ : ∀ x y, C (φ x) y = B x y)
    (hρ : WeakOn (⇑ρ) {p | Direction p}) (hs : ∀ x, Continuous fun g ↦ ρ g x) :
    ∃ e : E ≃L[ℂ] F, (∀ x, e x = φ x) ∧ ∀ g x, e (π g x) = ρ g (e x) := by
  obtain ⟨Q,n,i,j,v,m⟩ := small_model a
  exact m.equiv (flip_pair hc) (φ := φ) (fun y x ↦ hφ x y) hρ
    (fun x ↦ (hs x).comp continuous_subtypeVal)
    (fun x ↦ by rw [map_one,map_one]; rfl)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
