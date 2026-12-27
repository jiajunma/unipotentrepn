import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationClosed
import CombUnipotent.Analysis.IntegralGradedProduct

/-! # Compact reproduction for two smooth Fréchet spaces -/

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
open StarExact StarExact.IntegralTests

section

variable {G I : Type} [Group G]
  {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]

def sumAction (u : ∀ i, G →* (E i →L[ℂ] E i)) :
    G →* ((∀ i, E i) →L[ℂ] (∀ i, E i)) where
  toFun := piAct (fun i ↦ ⇑(u i))
  map_one' := by
    ext x i
    change u i 1 (x i) = x i
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x i
    change u i (g*h) (x i) = u i g (u i h (x i))
    rw [map_mul]
    rfl

end

variable {V K G X Y Z I : Type} [Group G] [Group K]
  [AddCommGroup V] [Module ℂ V] [Fintype I]
  [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [PolynormableSpace ℂ X] [FirstCountableTopology X] [CompleteSpace X]
  [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [PolynormableSpace ℂ Y] [FirstCountableTopology Y] [CompleteSpace Y] [T2Space Y]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {P : Paths V G I} {i : K →* G} {t : G →* (X →L[ℂ] X)} {r : G →* (Y →L[ℂ] Y)}
  [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  {s : G → Z →L[ℂ] Z} {M : Pairing Y Z}

/-- This version of closed range does not refer to partitions,
associated cycles or the inductive construction of a unitary form. -/
theorem frechet_closed
    (ht : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (c : CompactSource dk i r s M)
    (A : Moment.Differential P t) (B : Moment.Differential P r)
    (h : OnLayers P i t r) : ClosedImages t r := by
  have ha : Layers.Admits dk i r :=
    ⟨inferInstance,inferInstance,inferInstance,c.inverse,accepts_compact c.inverse⟩
  intro p he
  apply closed_of_finite h A B ha p he
  intro y hy hf
  have hc : Continuous fun k ↦ r (i k) y := by
    simpa only [Function.comp_def,map_inv,inv_inv] using (c.inverse y).comp continuous_inv
  exact reproduced_mem_range c.paired c.finite (accepts_compact ht) c.weak he hy
    (reproduced_inverse (finite_reproduced dk i r y hc hf))

end Globalization

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
