import CombUnipotent.Theory.GoodOscillatorUniversal

/-! # Compatible actions and antipodes in a prescribed enveloping model -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open NormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : ClassicalGroup} (a : S.CoverData)
variable {B : Type} [Ring B] [Algebra ℂ B] {D : Directions S.G B}

/-- Identification of an existing model by the defining matrix velocities of
its generators. These data do not involve a representation of the group. -/
structure Realization (S : ClassicalGroup) {B : Type} [Ring B] [Algebra ℂ B] (D : Directions S.G B) where
  cover : S.CoverData
  iso : B ≃ₐ[ℂ] Envelope (realLie cover)
  velocity : ∀ r : D.generators, ∃ X : realLie cover,
    iso r = inclusion (realLie cover) X ∧
    HasDerivAt (S.native.represent ∘ D.curve r) X.val 0

def directions : Directions S.G (Envelope (realLie a)) :=
  GoodDirections.Generators.dirs a (generators a)

def standard : Realization S (directions a) where
  cover := a
  iso := AlgEquiv.refl
  velocity r :=
    ⟨tangentMatrix a r.prop.choose,r.prop.choose_spec.symm,
      GoodDirections.velocity a r.prop.choose⟩

theorem full : GoodDirections.Full S (directions a) := GoodDirections.Generators.full _ _

namespace Realization

variable (v : Realization S D)

def antipode : Antipode D where
  op := v.iso.symm.toLinearMap.comp ((reversal _).comp v.iso.toLinearMap)
  one := by
    change v.iso.symm (reversal _ (v.iso 1)) = _
    rw [map_one,reversal_one,map_one]
  product x y := by
    change v.iso.symm (reversal _ (v.iso (x * y))) = _
    rw [map_mul,reversal_mul,map_mul]
    rfl
  negative r := by
    obtain ⟨X,hx,_⟩ := v.velocity r
    change v.iso.symm (reversal _ (v.iso r)) = _
    rw [hx,reversal_inclusion,← hx,map_neg,AlgEquiv.symm_apply_apply]

include v in
theorem direction_of_add (h : ∀ r s t, D.curve r (s+t) = D.curve r s * D.curve r t)
    (r : D.generators) : Direction (D.curve r) := by
  obtain ⟨⟨_,X,hX,rfl⟩,_,hd⟩ := v.velocity r
  rw [GoodDirections.eq_axis v.cover (X := ⟨X,hX⟩) (h r) hd]
  exact GoodDirections.direction _ _

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
    {π : S.G →* (E →L[ℂ] E)} (w : WeakAction π)

def action : B →ₐ[ℂ] Module.End ℂ E :=
  (WeakAction.enveloping v.cover w).comp v.iso.toAlgHom

theorem compatible (h : ∀ r s t, D.curve r (s+t) = D.curve r s * D.curve r t) :
    Compatible D π (v.action w) := by
  intro r u L
  obtain ⟨X,hx,hd⟩ := v.velocity r
  change HasDerivAt _ (L (WeakAction.enveloping v.cover w (v.iso r) u)) _
  rw [hx]
  exact WeakAction.generator_test v.cover w X u L (v.direction_of_add h r) hd

end Realization

end BMSZ.Theory.GoodOscillator
