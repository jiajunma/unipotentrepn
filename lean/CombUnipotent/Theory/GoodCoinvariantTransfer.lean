import CombUnipotent.Theory.GoodCoinvariantVerified
import CombUnipotent.Theory.GoodTowerCenter

/-! # The registered categories preserve the rows and the central equations -/

noncomputable section

namespace BMSZ.Theory.GoodCoinvariant
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower

variable {D : LocalData} {T : Tower} {W : Tensors T} {A : Atlas T}
  {L : Stages} {C : Charts T} {b : Coordinates C L} {d : Components C A}
  {c : d.ContinuousNeg} {x : ℕ} {xs : DualPart} {p : Paint (x :: xs)}
  {hd : 2 ≤ (L.obj p).sig.dim} {S : Stage} {s : Kind} {z : Signs}
  {u : Position C S s z} {K : Set S.R}

def transfer_row (m : Doubled D W b c p hd) : Doubled (verified D) W b c p hd :=
  {m with scope := fun X h ↦ m.scope X h}

theorem transfer_families (m : Families D W b c) : Families (verified D) W b c where
  covers := m.covers
  cycles := m.cycles
  scalar p h := by
    obtain ⟨k⟩ := m.scalar p h
    exact ⟨⟨k.tests,k.registered,k.assigned,k.scalar,k.read⟩⟩
  seed := m.seed
  small := m.small
  large p h := ⟨transfer_row (m.large p h).some⟩

theorem transfer_ideal (k : FullIdeal D u K) : FullIdeal (verified D) u K := by
  cases k with
  | single p => exact .single p
  | fixed p o => exact .fixed p ⟨o.exceptional,o.first,o.second⟩

end BMSZ.Theory.GoodCoinvariant
