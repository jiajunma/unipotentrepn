import CombUnipotent.Analysis.IntegralCycleFamilyRecognition

/-! # Recovering the actual weak class from the ranks of one good filtration -/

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
open SquareRoot
variable {A : ClassicalGroup} (d : A.CoverData) (xs : DualPart)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : A.G →* (X →L[ℂ] X)} {u : SYD.Cycle}

abbrev covariance (π : A.G →* (X →L[ℂ] X)) :=
  PolynomialImage.Covariant (shared A) (compact d.standard.line)
    (A.native.paths d.finite) A.native.K.subtype π

theorem rank_of_actual (h : (actual d xs).has π u) : ranked d xs π u := by
  obtain ⟨ρ,v,he,hv,rfl⟩ := h
  rw [← he]
  exact ranks d hv

/-- On the genuine domain an unmarked rank reading supplies the marked
class, with compact continuation and the correct orbit bound. -/
theorem actual_of_rank (hg : InductionStep.Genuine A.native.defining π)
    (hc : covariance d π) (hs : ∀ x, Continuous fun g ↦ π g x)
    (ha : Layers.Admits A.dk A.native.K.subtype π) (h : ranked d xs π u) :
    (actual d xs).has π u := by
  obtain ⟨F,f,hf⟩ := h
  have hv : (reader d xs).valid f.compact := by
    obtain ⟨n,hn,_⟩ := hf
    exact Cycle.valid_iff.mpr ⟨Polarized.graded_noetherian f,⟨n,hn⟩,
      graded_extension f (real_shared d) ha (A.native.paths_linear d.finite)
        hc (factors d hg)⟩
  refine ⟨π,_,rfl,⟨hs,ha,F,f,hv,rfl⟩,?_⟩
  exact reads_unique (orbitRanks A.space xs)
    (((index A xs).forgets (shared_normal A)).reads (shared_covers d) hv) hf

section Frechet

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [PolynormableSpace ℂ Y] [CompleteSpace Y] [T2Space Y] [FirstCountableTopology Y]
  {ρ : A.G →* (Y →L[ℂ] Y)}

/-- For the smooth Fréchet models all compact averaging conditions follow
from continuity. -/
theorem compact_admits (hs : ∀ y, Continuous fun g ↦ ρ g y) :
    Layers.Admits A.dk A.native.K.subtype ρ := by
  have h (y) : Continuous fun k : A.native.K ↦ ρ (k.val)⁻¹ y :=
    (hs y).comp continuous_subtypeVal.inv
  exact ⟨inferInstance,inferInstance,inferInstance,h,accepts_compact h⟩

theorem actual_iff_ranked (hg : InductionStep.Genuine A.native.defining ρ)
    (hc : covariance d ρ) (hs : ∀ y, Continuous fun g ↦ ρ g y) :
    (actual d xs).has ρ u ↔ ranked d xs ρ u :=
  ⟨rank_of_actual d xs,actual_of_rank d xs hg hc hs (compact_admits hs)⟩

end Frechet
end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
