import CombUnipotent.Theory.SiegelRegisteredScope
import CombUnipotent.Theory.GoodIntegralOpenPacket

/-! # The same group catalog, Howe registration and infinitesimal models -/

noncomputable section

namespace BMSZ.Theory.SiegelRegistered
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open GoodIntegral GoodCoinvariant GoodParameter GoodOscillator GoodDifferential
open DualPart Orbit Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
variable (D : LocalData) {M : Models}

/-- Discard every endpoint assumption before closing under the proved case. -/
def reduced : LocalData := close (trim D)

theorem reduced_mem (P : Family.SiegelProblem) : P ∈ (reduced D).siegel ↔
    if endpoint P then EndpointData P else P ∈ D.siegel := by
  rw [reduced,close_mem,trim_mem,verified]
  split <;> simp_all

theorem assumptions [LocalAssumptions (trim D)] : LocalAssumptions (reduced D) :=
  extended (trim D)

theorem registered : M.Registered (reduced D) ↔ M.Registered (trim D) :=
  ⟨fun r ↦ ⟨r.categories,r.pairs⟩,fun r ↦ ⟨r.categories,r.pairs⟩⟩

def catalog (b : Catalog (trim D) M) : Catalog (reduced D) M :=
  fun s z h ↦ {b s z h with registered := (b s z h).registered}

theorem same_group (b : Catalog (trim D) M) (s z h) :
    (catalog D b s z h).base = (b s z h).base := rfl

def lie {b : Catalog (trim D) M} (t : LieModels b) : LieModels (catalog D b) :=
  fun s z h ↦ {
    iso := (t s z h).iso
    directions := (t s z h).directions
    indexes := (t s z h).indexes
    diagram := (t s z h).diagram
    roots := (t s z h).roots
    evaluations := (t s z h).evaluations
    normalized := (t s z h).normalized }

end BMSZ.Theory.SiegelRegistered
