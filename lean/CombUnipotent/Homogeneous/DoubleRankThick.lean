import CombUnipotent.Homogeneous.DoubleRankTensor
import CombUnipotent.Homogeneous.DoubleRankComparison

/-! # The determinant on the full associated class of a filtered symbol -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

open OrbitFibre

variable [FiniteDimensional ℂ V]
  {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly V) X] [Module ℂ X]
  [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly V) X]
  {v : G → X →+ X} {d : Compatible s v}
  {K' : Type*} {ρ : K' → G} {w : K' → X →+ X}

open Characters

/-- The compact determinant acts on every ideal layer. The depth
of the ideal filtration is independent of the twist. -/
theorem associatedClass_determinant (hs : AC.ClassicalCover s) (hρ : Covers s ρ)
    (hv : Cycle.Valid s ρ ys w) :
    associatedClass hs hρ ys (Characters.scale (fun k ↦ character s 1 1 (ρ k)) w) =
      determinantClass hs ys (associatedClass hs hρ ys w) := by
  obtain ⟨hM,⟨m,hm⟩,v,rfl,d,hd⟩ := valid_iff.mp hv
  let J := (orbitRanks_placed C ys).index s
  let A := (Stabilizer.associated J hρ).via ρ
  have ha : A.valid v := hv
  have hb : A.valid (Characters.scale (character s 1 1) v) :=
    symbol_valid_character hv 1 1
  have hP := preserve d ys
  have hT := preserve (multiplied d (character s 1 1)) ys
  change AC.Bundles.extend hs ys (A.value (Characters.scale (character s 1 1) v)) =
    determinantClass hs ys (AC.Bundles.extend hs ys (A.value v))
  rw [determinantClass_extend,Associated.powers ha hP m hm,Associated.powers hb hT m hm]
  apply congrArg (AC.Bundles.extend hs ys)
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have : Module.Finite (Analysis.SectionTen.Moment.Poly V) (power X (output C ys) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have hz := layer_killed X (output C ys) n
  have e := (Stabilizer.reduced J).thin hρ (hd.layer hP n) (Associated.valid_layer ha hP n) hz
  refine ((Stabilizer.reduced J).thin hρ ((Cycle.algebraic hd 1 1).layer hT n)
    (Associated.valid_layer hb hT n) hz).trans ?_
  refine (reduced_action_eq J (layer_scale hP hT n) _
    (multiplied (d.layer hP n) (character s 1 1))).trans ?_
  exact (determinant_reduced J (hd.layer hP n)).trans
    (congrArg (determinantAssignment s ys).onK e.symm)

end BMSZ.Homogeneous
