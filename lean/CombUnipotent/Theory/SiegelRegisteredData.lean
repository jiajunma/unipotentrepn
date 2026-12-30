import CombUnipotent.Theory.SiegelRegisteredStages

/-! # Flag data without an exceptional Rallis or open-cell input -/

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
attribute [local instance] assumptions
variable [LocalAssumptions (trim D)] (b : Catalog (reduced D) M)
  (r : M.Registered) (t : LieModels b)
open Directional WavefrontRow

/-- All external assumptions are on the trimmed ledger. On an exceptional
flag one only supplies ordinary Harish-Chandra theory for a single
choice of scalar section spaces. -/
structure Data : Prop where
  geometry : Groups b
  stages : ∀ {xs : DualPart} (p : Paint xs), b.stages.obj p ∈ (trim D).globalizations
  flags : ∀ {xs : DualPart} {x : ℕ} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
    ∃ (m : GoodOscillator.Row (M.tensors r.stable) (b.coordinates r geometry.pairs) p hd)
      (h : m.Scoped (t.model p) (t.model p.tail) (t.hc p.tail) (reduced D)
        ((Catalog.category r geometry.smooth).continuous_neg (Catalog.components r geometry.smooth)))
      (k : _) (u : m.Z.family.Coordinates k),
      let q := m.base (t.model p) (t.model p.tail) (t.hc p.tail) h
      Input q u ∧ Representatives q (nativeFactors q u)

namespace Data
variable {D b r t} (v : Data D b r t)
include v

omit [LocalAssumptions (trim D)] in
theorem openData : OpenData b r t := by
  refine ⟨v.geometry,v.stages,?_⟩
  intro xs x p hd
  obtain ⟨m,h,k,u,e,g⟩ := v.flags p hd
  let q := m.base (t.model p) (t.model p.tail) (t.hc p.tail) h
  exact ⟨m,h,k,u,(compared q u).mpr e,g⟩

theorem integrals : v.openData.siegel.Integrals v.openData.siegel.parabolic.registered.plan :=
  v.openData.integrals

theorem flags_verified : AllFlags v.openData.siegel := v.openData.all_flags

end Data

end BMSZ.Theory.SiegelRegistered
