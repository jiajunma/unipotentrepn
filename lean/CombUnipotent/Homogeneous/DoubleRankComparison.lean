import CombUnipotent.Homogeneous.DoubleRankAssociated
import CombUnipotent.AC.LayerReading

/-! # Comparison with the full bundle cycle under compact restriction -/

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

/-- Continuation of the compact symbol to the algebraic group
gives the same class as the full bundle construction of Section 8. -/
theorem associatedClass_cycle (hs : AC.ClassicalCover s) (hρ : Covers s ρ)
    (ha : d.Algebraic) (hv : Cycle.Valid s ρ ys (v ∘ ρ)) :
    (AC.Mixed.classes s ys).valid v ∧
    associatedClass hs hρ ys (v ∘ ρ) = AC.Bundles.cycle hs ys v := by
  obtain ⟨hM,⟨m,hm⟩,_⟩ := valid_iff.mp hv
  let J := (orbitRanks_placed C ys).index s
  let A := (Stabilizer.associated J hρ).via ρ
  have hx : A.valid v := hv
  have hy : (AC.classes s ys).valid v :=
    valid_iff.mpr ⟨hM,⟨m,hm⟩,v,rfl,d,ha⟩
  obtain ⟨hy',e⟩ := AC.Mixed.matching ha hy
  refine ⟨hy',?_⟩
  rw [AC.Bundles.cycle,e]
  change AC.Bundles.extend hs ys (A.value v) = _
  have hp := preserve d ys
  rw [Associated.powers hx hp m hm,Associated.powers hy hp m hm]
  apply congrArg (AC.Bundles.extend hs ys)
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hz := layer_killed X (output C ys) n
  have hl := ha.layer hp n
  exact ((Stabilizer.reduced J).thin hρ hl (Associated.valid_layer hx hp n) hz).trans
    ((Stabilizer.reduced J).thin (AC.covers_id s) hl (Associated.valid_layer hy hp n) hz).symm

theorem associatedClass_actual (hs : AC.ClassicalCover s) (hρ : Covers s ρ)
    (hv : Cycle.Valid s ρ ys w) :
    associatedClass hs hρ ys w ∈ actual (orbitBundles s ys) := by
  obtain ⟨_,_,v,rfl,d,ha⟩ := valid_iff.mp hv
  obtain ⟨hy,e⟩ := associatedClass_cycle hs hρ ha hv
  rw [e]
  exact AC.Bundles.cycle_actual hs hy

end BMSZ.Homogeneous
