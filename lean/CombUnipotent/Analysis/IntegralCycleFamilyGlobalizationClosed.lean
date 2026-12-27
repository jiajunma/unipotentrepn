import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationQuotient

/-! # Closed range from full faithfulness on compact finite modules -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Globalization
open StarExact StarExact.Decay

variable {V K G X Y I : Type} [Group G] [Group K]
  [AddCommGroup V] [Module ℂ V] [Fintype I]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

/-- The standard extension theorem on closed subrepresentations of the
target and Hausdorff quotients of the source. -/
def OnLayers (P : Paths V G I) (i : K →* G)
    (t : G →* (X →L[ℂ] X)) (r : G →* (Y →L[ℂ] Y)) : Prop :=
  ∀ (N : Submodule ℂ X), IsClosed (N : Set X) →
  ∀ (hN : ∀ g x, x ∈ N → t g x ∈ N)
    (S : Submodule ℂ Y), IsClosed (S : Set Y) →
  ∀ (hs : ∀ g y, y ∈ S → r g y ∈ S),
    Full P i (restricted r S hs) (quotient t N hN)

variable {P : Paths V G I} {i : K →* G} {t : G →* (X →L[ℂ] X)} {r : G →* (Y →L[ℂ] Y)}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
  [PolynormableSpace ℂ X] [PolynormableSpace ℂ Y] [T2Space Y]

/-- A compact finite vector in the closure already in the range lifts
to the quotient by the kernel. The algebraic inverse on the resulting
finite module then extends continuously by full faithfulness. -/
theorem closed_of_finite
    (h : OnLayers P i t r) (A : Moment.Differential P t) (B : Moment.Differential P r)
    (hr : Layers.Admits dk i r)
    (p : X →L[ℂ] Y) (he : ∀ g x, p (t g x) = r g (p x))
    (hf : ∀ y, y ∈ closure (Set.range p) → FiniteOrbit i r y → y ∈ Set.range p) :
    IsClosed (Set.range p) := by
  let S := p.range.topologicalClosure
  have hc : IsClosed (S : Set Y) := p.range.isClosed_topologicalClosure
  have hS := hr.subspace S hc (stable he)
  have := hS.dual
  have := separating_quotient p.isClosed_ker
  obtain ⟨D⟩ := A.exists_quotient (r := quotient t p.ker (kernel_stable he))
    p.ker.mkQL (fun _ _ ↦ rfl) p.ker.mkQ_surjective
  have hfin (y : S) (hy : FiniteOrbit i (restricted r S (stable he)) y) :
      y ∈ Set.range (reduced p) := by
    have hv : FiniteOrbit i r y.val :=
      FiniteOrbit.map (σ := restricted r S (stable he)) S.subtypeL (fun _ _ ↦ rfl) hy
    obtain ⟨x,hx⟩ := hf _ y.prop hv
    exact ⟨p.ker.mkQ x,Subtype.ext hx⟩
  have hs := onto (h p.ker p.isClosed_ker (kernel_stable he) S hc (stable he))
    D (B.subspace hc (stable he)) reduced_injective (reduced_equivariant he) hfin
    (finite_dense hS.strong hS.average)
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨z,hz⟩ := hs ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := p.ker.mkQ_surjective z
  exact ⟨x,congrArg Subtype.val hz⟩

end Globalization

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
