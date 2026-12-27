import CombUnipotent.Analysis.OpenCellCompactTenInduction

/-! # The induced target as a closed space of fixed sections -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell.Induction
variable {A U R : ClassicalGroup}
variable {W : Type} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [T2Space W] [CompleteSpace W] [FirstCountableTopology W] [PolynormableSpace ℂ W]

/-- No completeness or countability assertion for the induced space
needs to be added to Theorem 7.5. -/
def Sections.induced (U : ClassicalGroup) {G : Type*} [Group G]
    (δ : G →* (W →L[ℂ] W)) (τ : U.G →* (fixed δ →L[ℂ] fixed δ)) : Sections U := by
  haveI : IsUniformAddGroup (fixed δ) := .comap (fixed δ).toAddSubgroup.subtype
  haveI : CompleteSpace (fixed δ) := (fixed_closed (δ := δ)).completeSpace_coe
  haveI : FirstCountableTopology (fixed δ) :=
    Topology.IsInducing.subtypeVal.firstCountableTopology
  exact ⟨fixed δ,τ⟩

variable {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V]
  {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Family

variable (F : Family A U R s xs q)

variable {W' X X' : Type}
  [AddCommGroup W'] [Module ℂ W'] [TopologicalSpace W']
  [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [T2Space X] [CompleteSpace X] [FirstCountableTopology X] [PolynormableSpace ℂ X]
  [AddCommGroup X'] [Module ℂ X'] [TopologicalSpace X']

theorem induces_fixed {δ : A.G →* (W →L[ℂ] W)} {τ : R.G →* (X →L[ℂ] X)}
    {ρ : R.G → X' →L[ℂ] X'} {B : Pairing X X'}
    {μ : U.G →* (fixed δ →L[ℂ] fixed δ)} {σ : U.G → W' →L[ℂ] W'}
    (hL : CompactSource R.dk R.native.K.subtype τ ρ B)
    (h : Presents A.dg (coefficients π J) B (τ ∘ F.j) (τ ∘ F.ι) μ)
    {Q : ℝ≥0 → Pairing (fixed δ) W' → Prop}
    (hY : ∃ c : ℝ≥0, 0 < c ∧ ∃ C : Pairing (fixed δ) W', Q c C ∧
      CompactSource (c • U.dk) U.native.K.subtype μ σ C)
    (hv : F.W.has μ (InducedWeak s xs q v)) :
    F.SectionInduction π J v ⟨X,τ⟩ (Sections.induced U δ μ) := by
  obtain ⟨c,hc,C,_,hC⟩ := hY
  exact F.section_induction _ _ hL h ⟨c,hc,C,hC⟩ hv

end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
