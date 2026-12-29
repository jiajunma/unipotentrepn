import CombUnipotent.Homogeneous.DoubleRankGenuine
import CombUnipotent.Homogeneous.DoubleRankWeak
import CombUnipotent.Analysis.IntegralCycleReflectionReading

/-! # Central character and weak cycle on the actual thickened symbol -/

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
  {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly V) X] [Module ℂ X] [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly V) X]
  {v : G → X →+ X} {d : Compatible s v}
  {K' : Type*} {ρ : K' → G} {w : K' → X →+ X}

/-- The full class obtained by dévissage and extension of scalars. -/
def associatedClass (hs : AC.ClassicalCover s) (hρ : Covers s ρ)
    (ys : DualPart) (w : K' → X →+ X) : GroupOf s ys :=
  AC.Bundles.extend hs ys ((Stabilizer.canonical ys hρ).value w)

theorem associatedClass_matching (hs : AC.ClassicalCover s) (hρ : Covers s ρ)
    (hv : Cycle.Valid s ρ ys w) :
    associatedClass hs hρ ys w ∈ matchingSector hs ys := by
  obtain ⟨hM,⟨m,hm⟩,v,rfl,d,hd⟩ := valid_iff.mp hv
  let J := (orbitRanks_placed C ys).index s
  let A := (Stabilizer.associated J hρ).via ρ
  have ha : A.valid v := hv
  have hP := preserve d ys
  change AC.Bundles.extend hs ys (A.value v) ∈ matchingSector hs ys
  rw [Associated.powers ha hP m hm,map_sum]
  apply Submodule.sum_mem
  intro n _
  have : Module.Finite (Analysis.SectionTen.Moment.Poly V) (power X (output C ys) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have e := (Stabilizer.reduced J).thin hρ (hd.layer hP n)
    (Associated.valid_layer ha hP n) (layer_killed X (output C ys) n)
  refine (congrArg (AC.Bundles.extend hs ys) e).symm ▸ ?_
  change AC.Bundles.extend hs ys (∑ i : (orbitRanks C ys).points, Stabilizer.term _ i) ∈ _
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ term_matching hs (hd.layer hP n) i

theorem fullWeak_associated (hs : AC.ClassicalCover s) (hρ : Covers s ρ)
    (hv : Cycle.Valid s ρ ys w) {z : SYD.Cycle} (hz : (orbitRanks C ys).reads X z) :
    fullWeak s ys (associatedClass hs hρ ys w) = (1 : ℂ) ⊗ₜ[ℤ] z := by
  rw [associatedClass,fullWeak_extend,
    ← Stabilizer.SquareRoot.reads_unique _ (Stabilizer.canonical_reads hρ hv) hz]
  rfl

end BMSZ.Homogeneous
