import CombUnipotent.Howe.JointActual
import CombUnipotent.Theory.GoodOscillatorCentral
import CombUnipotent.Theory.GoodDirectionsCatalog

/-! # Real Lie models fixed once per group, independent of the orbit and the lift -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

variable {D : LocalData} {M : Models} {s : Kind} {z : Signs} {f : RealForm D M s z}

structure AtGroup (f : RealForm D M s z) where
  iso : f.R ≃ₐ[ℂ] Envelope (realLie f.cover)
  directions : f.dirs = GoodDirections.Generators.dirs f.cover (mapped f.cover iso)
  indexes : ∀ x ∈ invariant f.F, ∃ i, f.F.inv i = x
  diagram : ∀ x ∈ (mappedRealization f.cover iso directions).tangent,
    f.F.swap x ∈ (mappedRealization f.cover iso directions).tangent
  roots : Triangle (mappedRealization f.cover iso directions).tangent (f.base.sig.dim / 2)
  evaluations : ∀ l : List ℂ, ∀ h : l.length = f.base.sig.dim / 2,
    ∃ P : roots.Evaluations l,
      (∀ i, P.forward (f.F.inv i).val = f.hc l h (f.F.inv i)) ∧
      (∀ i, P.backward (f.F.inv i).val =
        f.hc (l.map Neg.neg) (by rwa [List.length_map]) (f.F.inv i))

namespace AtGroup

variable (u : AtGroup f)

def realization : Realization f.base f.dirs :=
  mappedRealization _ u.iso u.directions

def harishChandra : u.realization.HarishChandra f.center where
  toFullCenter := full_center f.F u.realization f.center f.input u.indexes u.diagram
  roots := u.roots
  evaluations l h := by
    obtain ⟨P,hf,hb⟩ := u.evaluations l h
    refine ⟨P,fun i ↦ ?_,fun i ↦ ?_⟩
    · rw [← f.input,hf,f.eval]
    rw [← f.input,hb,f.eval]

end AtGroup

/-- The upper matrix convention determines the coordinates in which
the weights and the half sum of roots are read. This is a condition
on a single group, independent of its partners and representations. -/
structure MatrixModel (f : RealForm D M s z) extends AtGroup f where
  normalized : BMSZ.Howe.JointTest.NormalizedChart toAtGroup.harishChandra

def LieModels (b : Catalog D M) := ∀ s z h, MatrixModel (b s z h)

namespace LieModels

variable {b : Catalog D M} (u : LieModels b)

include u in
theorem canonical : GoodDirections.Canonical b := fun s z h ↦
  ⟨_,(u s z h).directions⟩

include u in
theorem velocities : GoodDirections.Velocities b := (canonical u).velocities

variable [LocalAssumptions D] {xs : DualPart} (p : Paint xs)

def model : ModelAt (b.stages.obj p) :=
  (u _ _ (parameter p).valid).realization

def hc : (u.model p).HarishChandra (b.stages.obj p).center :=
  (u _ _ (parameter p).valid).harishChandra

end LieModels

end BMSZ.Theory.GoodOscillator
