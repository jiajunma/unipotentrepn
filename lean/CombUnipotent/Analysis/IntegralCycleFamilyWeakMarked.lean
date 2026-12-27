import CombUnipotent.Analysis.IntegralCycleFamilyWeakDomain

/-! # Finite sums on the actual bounded marked assignment -/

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

open StarExact.IntegralTests

variable {A : ClassicalGroup} (d : A.CoverData) {xs : DualPart}
  {I : Type} [Fintype I] {Y : I → Type}
  [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] [∀ i, TopologicalSpace (Y i)]

abbrev reader (xs : DualPart) :=
  ((index A xs).reduced.{0} (shared_normal A)).associated (shared_covers d)

/-- The actual bounded assignment takes the sum of the marked cycles
on the finite product of the underlying smooth representations. -/
theorem marked_sum {t : ∀ i, A.G →* (Y i →L[ℂ] Y i)} {v : I → MarkedCycle}
    (h : ∀ i, (assignment d xs).has (t i) (v i)) :
    ∃ r : A.G →* ((∀ i, Y i) →L[ℂ] (∀ i, Y i)),
      ⇑r = piAct (fun i ↦ ⇑(t i)) ∧ (assignment d xs).has r (∑ i, v i) := by
  have hA : ∀ i, Layers.Admits A.dk A.native.K.subtype (t i) :=
    fun i ↦ (h i).2.1
  have hG := fun i ↦ (hA i).group
  have hP := fun i ↦ (hA i).poly
  have hT := fun i ↦ (hA i).separated
  have hF : ∀ i, ∃ (F : Layers A.V (Y i))
      (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑(t i)) F),
      (reader d xs).valid g.compact ∧ (reader d xs).value g.compact = v i :=
    fun i ↦ (h i).2.2
  choose F g hg hv using hF
  let G := Layers.Good.sum g
  have := Polarized.graded_noetherian G
  have he (i : I) (k : A.native.K) (x : (Layers.product F).Gr) :
      Layers.splitEquiv F (G.compact k x) i =
        (g i).compact k (Layers.splitEquiv F x i) :=
    (Layers.projection F i).equivariant G (g i) (fun _ _ ↦ rfl) k x
  obtain ⟨ha,hb⟩ := sum_formula (Layers.splitEquiv F) (reader d xs)
    (((index A xs).reduced (shared_normal A)).domain (shared_covers d)) hg he
  have hs := fun i ↦ (hA i).strong
  refine ⟨G.hom,rfl,?_,⟨inferInstance,inferInstance,inferInstance,?_,?_⟩,_,G,ha,?_⟩
  · intro x
    exact continuous_pi fun i ↦ (h i).1 (x i)
  · exact strong_sum hs
  · exact accepts_sum hs (fun i ↦ (hA i).average)
  exact hb.trans (Finset.sum_congr rfl (fun i _ ↦ hv i))

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
