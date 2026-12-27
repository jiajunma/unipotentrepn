import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionTarget

/-! # Two wavefront cycles suffice at the real parabolic -/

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

namespace Weak

section
variable {A : ClassicalGroup} (d : A.CoverData) (xs : DualPart)
  {X : Type} [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [PolynormableSpace ℂ X] [CompleteSpace X] [T2Space X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {u v : SYD.Cycle}

theorem ranks_unique (hg : InductionStep.Genuine A.native.defining π)
    (hc : covariance d π) (hs : ∀ x, Continuous fun g ↦ π g x)
    (hu : ranked d xs π u) (hv : ranked d xs π v) : u = v :=
  (actual d xs).equiv ((actual_iff_ranked d xs hg hc hs).mpr hu)
    ((actual_iff_ranked d xs hg hc hs).mpr hv)
    (ContinuousLinearEquiv.refl ℂ X) (fun _ _ ↦ rfl)

end

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- The two Schmid--Vilonen identities for an actual pair of wavefront
cycles, and the Barbasch--Vogan induction formula on their support.
Neither marked classes nor values of a weak assignment enter this input. -/
structure RealCycles (π : A.G →* (X →L[ℂ] X)) (ρ : U.G →* (Y →L[ℂ] Y)) where
  source : real_source u
  target : real_target u
  source_sv : ranked (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))
    π (RealClasses.encode source)
  target_sv : ranked (Z.phase i).target (doubledOrbit s xs (q.1+q.2))
    ρ (RealClasses.encode target)
  induced : ∃ a, at_support u source a ∧
    target = ∑ z ∈ source.support, source z • a z

section
variable {E D : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E] [FirstCountableTopology E]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D] [FirstCountableTopology D]
  {π : A.G →* (E →L[ℂ] E)} {ρ : U.G →* (D →L[ℂ] D)}

/-- The comparison is independent of the source filtration used in the
construction. It also verifies membership of the target in the domain. -/
def RealCycles.transfer
    (g : InductionStep.Genuine A.native.defining π) (g' : InductionStep.Genuine U.native.defining ρ)
    (c : covariance (Z.phase k).source π) (c' : covariance (Z.phase i).target ρ)
    (h : ∀ x, Continuous fun a ↦ π a x) (h' : ∀ y, Continuous fun b ↦ ρ b y)
    (w : RealCycles Z u π ρ) : RealTransfer u π ρ where
  before m := m = w.source
  after n := n = w.target
  source_sv m hm := RealClasses.encode_injective (ranks_unique _ _ g c h hm w.source_sv)
  transfer m hm := by
    obtain ⟨a,ha,he⟩ := w.induced
    subst m
    exact ⟨a,ha,he.symm⟩
  target_sv n hn := by
    subst n
    exact (actual_iff_ranked _ _ g' c' h').mpr w.target_sv

end
end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
