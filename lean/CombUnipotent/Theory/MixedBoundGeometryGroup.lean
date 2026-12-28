import CombUnipotent.Theory.MixedBoundGeometryCatalog
import CombUnipotent.Theory.MixedIntegralCatalog

/-! # Stable annihilation on the mixed group before choosing any local sign -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module

variable {S : Stage} (u : OrbitFrame S)


open GoodCoinvariant
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M)

open MixedParameter
variable (k : Key)

def Requirements : Prop :=
  Estimates (frame b k false) (MixedParameter.point b k false (model b k).registered)

theorem mixed_stage (h : Requirements b k) (r : M.Registered D) :
    StableBound b r (fun _ ↦ false) k := by
  let t := (model b k).registered
  have ho : DualOrbit (stage b k false).rows (root (stage b k false).sig.kind) := by
    rw [MixedParameter.kind]
    exact k.orbit
  intro x q hb hi
  obtain ⟨v,hv⟩ := hb.bounded
  rw [MixedParameter.cycles] at hv
  rw [MixedParameter.dense q,← Annihilator.coe]
  exact bounded (frame b k false) (MixedParameter.point b k false t) (adjoint b k false t)
    q.smooth (model b k).cover ho h q.complete hi.2.1
    (Position.simple (u := position b r (fun _ ↦ false) k) hi) hb.central hb.genuine ⟨v,hv⟩

theorem mixed_group (h : Requirements b k) (r : M.Registered D)
    (a : SmoothCategory (M.representatives r.stable) (b.charts r)) :
    OnGroup b k := on_group b k r (fun _ ↦ false) a (mixed_stage b k h r)

open GoodSiegel.Data

variable {b} {r : M.Registered D}

theorem onGroup (m : GoodSiegel.Data b r) (h : Requirements (enlarged b) k) :
    MixedParameter.OnGroup (enlarged b) k :=
  mixed_group (enlarged b) k h (registration r) (originalCategory m.realized)

end BMSZ.Theory.MixedBound
