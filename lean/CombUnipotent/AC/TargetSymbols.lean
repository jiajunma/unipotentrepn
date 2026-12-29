import CombUnipotent.AC.Regular
import CombUnipotent.AC.HCExactCycles
import CombUnipotent.AC.DualVacuum
import CombUnipotent.AC.PBWPower
import CombUnipotent.AC.HCInheritance

/-! # Compatible good filtrations in the target vacuum coordinates -/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
  [FiniteDimensional ℂ V] {xs : DualPart}


namespace HC

/-- All compatible good filtrations of a fixed module.
There is no support condition in this data. -/
structure Filtration (M : HC s X) where
  levels : Layers V X
  good : Good levels M.K
  agrees : ∀ u, levels.act u = M.D (direction Q u)

theorem filtration_nonempty (hl : M.FiniteLength) : Nonempty (Filtration M) := by
  obtain ⟨F,hF,ha⟩ := M.exists_good hl
  exact ⟨F,hF,ha⟩

namespace Filtration

variable (F : Filtration M)

/-- A condition on symbols, with no assertion about the annihilator of M. -/
def Supported (xs : DualPart) : Prop :=
  ∃ n, power F.levels.Gr (sliceIdeal Q xs) n = ⊥

theorem supported_of_bounded (hb : M.bounded xs) : F.Supported xs :=
  power_of_bounded F.good F.agrees hb

def targetCycle (hs : ClassicalCover s) (xs : DualPart) : Bundles.GroupOf (dualCover s) xs :=
  Bundles.cycle (dual_classical hs) xs F.good.graded

theorem valid (hs : ClassicalCover s) (hp : F.Supported xs) :
    (Mixed.classes (dualCover s) xs).valid F.good.graded := by
  obtain ⟨n,hn⟩ := hp
  exact Commutative.valid_dual hs (Mixed.valid_graded M F.good F.agrees ⟨n,rank_power hn⟩)

theorem actual_target (hs : ClassicalCover s) (hp : F.Supported xs) :
    F.targetCycle hs xs ∈ Homogeneous.actual (orbitBundles (dualCover s) xs) :=
  Bundles.cycle_actual _ (F.valid hs hp)

theorem transport (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (hp : F.Supported xs) (U : Filtration M) :
    U.Supported xs ∧ F.targetCycle hs xs = U.targetCycle hs xs := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨hu,_,eq⟩ := Commutative.independent_dual hs M F.good U.good F.agrees U.agrees
    ⟨n,rank_power hn⟩
  refine ⟨?_,congrArg (Bundles.extend (dual_classical hs) xs) eq⟩
  unfold Supported
  rwa [slice_rank hx]

end Filtration
end HC

end BMSZ.AC
