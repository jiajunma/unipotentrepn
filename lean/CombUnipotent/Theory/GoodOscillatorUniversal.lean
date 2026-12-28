import CombUnipotent.Theory.GoodOscillatorLie
import CombUnipotent.Theory.GoodDirectionsVelocity

/-! # Generation of the complex algebra and the defining representation -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open scoped TensorProduct
attribute [local instance 2000] LieRing.ofAssociativeRing
variable (L : Type) [LieRing L] [LieAlgebra ℝ L]

theorem maps_ext {B : Type} [Ring B] [Algebra ℂ B] [Algebra ℝ B] [IsScalarTower ℝ ℂ B]
    {f g : Envelope L →ₐ[ℂ] B} (h : ∀ X : L, f (inclusion L X) = g (inclusion L X)) :
    f = g := by
  apply Algebra.TensorProduct.ext_ring
  apply UniversalEnvelopingAlgebra.hom_ext
  exact LieHom.ext h

theorem generators_span : Algebra.adjoin ℂ (Set.range (inclusion L)) = ⊤ := by
  let H := Algebra.adjoin ℂ (Set.range (inclusion L))
  let j : L →ₗ⁅ℝ⁆ H := {
    toFun X := ⟨inclusion L X,Algebra.subset_adjoin (Set.mem_range_self X)⟩
    map_add' X Y := Subtype.ext (map_add (inclusion L) X Y)
    map_smul' r X := Subtype.ext (map_smul (inclusion L) r X)
    map_lie' {X Y} := Subtype.ext (LieHom.map_lie (inclusion L) X Y) }
  have h : H.val.comp (extend j) = AlgHom.id ℂ (Envelope L) := by
    apply maps_ext L
    intro X
    rw [AlgHom.comp_apply,extend_inclusion]
    rfl
  apply top_unique
  intro x _
  exact (show (extend j x).val = x from DFunLike.congr_fun h x) ▸ (extend j x).prop

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
variable {S : ClassicalGroup} (a : S.CoverData)

theorem inclusion_injective : Function.Injective (inclusion (realLie a)) := by
  have h := extend_inclusion (realLie a).incl
  intro X Y e
  exact Subtype.ext ((h X).symm.trans ((congrArg (extend (realLie a).incl) e).trans (h Y)))

def tangentMatrix (X : real S.space) : realLie a :=
  ⟨matrices S.space X.val,X.val,X.prop,rfl⟩

def generators : GoodDirections.Generators S (Envelope (realLie a)) where
  i := {
    toFun X := inclusion (realLie a) (tangentMatrix a X)
    inj' := fun _ _ e ↦ Subtype.ext ((matrices S.space).injective
      (congrArg Subtype.val (inclusion_injective a e))) }
  span := by
    refine top_unique ((generators_span (realLie a)).ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨⟨_,X,hX,rfl⟩,rfl⟩
    exact ⟨⟨X,hX⟩,rfl⟩

end BMSZ.Theory.GoodOscillator
