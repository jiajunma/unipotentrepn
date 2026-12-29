import CombUnipotent.Analysis.NativeRallisReductiveSmall

/-! # The smooth embedding lemma for real reductive groups -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive MeasureTheory StarExact
open Closure
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K]
  [LocallyCompactSpace G] [FiniteDimensional ℝ R]
  {H : Type} [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [T2Space H] [FirstCountableTopology H] [CompleteSpace H]
  {σ : G →* (H →L[ℂ] H)}
  {B : Pairing E H}
  {F : Type} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [T2Space F] [FirstCountableTopology F] [CompleteSpace F]
  {ρ : G →* (F →L[ℂ] F)} {C : Pairing F H}

attribute [local instance] countable right inv

/-- JAMS Lemma 7.8, p. 44. The two pairings alone force injectivity
and equivariance of the given continuous linear map. Only weak second
derivatives along the real one-parameter subgroups are used on the
larger Fréchet space. -/
theorem lemma_7_8 (a : PairedCW d π σ B)
    (hc : QuotientDual.Paired (⇑ρ) (⇑σ) C)
    (φ : E →L[ℂ] F) (hφ : ∀ x y, C (φ x) y = B x y)
    (hρ : WeakOn (⇑ρ) {p | Direction p}) (hs : ∀ x, Continuous fun g ↦ ρ g x) :
    ∃ e : E ≃L[ℂ] F, (∀ x, e x = φ x) ∧ ∀ g x, e (π g x) = ρ g (e x) := by
  obtain ⟨Q,n,i,j,v,m⟩ := small_model a
  exact m.equiv (flip_pair hc) (φ := φ) (fun y x ↦ hφ x y) hρ
    (fun x ↦ (hs x).comp continuous_subtypeVal)
    (fun x ↦ by rw [map_one,map_one]; rfl)

end BMSZ.Analysis.OpenCell.Reductive
