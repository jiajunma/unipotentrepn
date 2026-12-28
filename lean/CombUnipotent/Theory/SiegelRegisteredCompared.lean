import CombUnipotent.Theory.SiegelRegisteredCatalog

/-! # The actual flag comparison after deleting all endpoint registrations -/

noncomputable section

namespace BMSZ.Theory.SiegelRegistered
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open GoodIntegral GoodCoinvariant GoodParameter GoodOscillator GoodDifferential
open Directional WavefrontRow
open DualPart Orbit Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
  (m : GoodParabolic.Base (reduced D) W b c p hd)
  {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

/-- One scalar realization of this same flag, with its assumptions
selected from the actual group kind and orbit size. -/
def Input : Prop :=
  ∃ Q : m.Z.family.SiegelFactors, flag Q = ⟨k,u⟩ ∧
    if endpoint (m.problem (nativeFactors m u)) then Nonempty (SiegelFourier.HC (m.problem Q))
    else m.problem Q ∈ D.siegel

theorem compared : Compared m u ↔ Input m u := by
  apply exists_congr
  intro Q
  exact and_congr_right fun _ ↦ reduced_mem D (m.problem Q)

theorem at_endpoint (he : endpoint (m.problem (nativeFactors m u))) :
    Compared m u ↔ ∃ Q : m.Z.family.SiegelFactors,
      flag Q = ⟨k,u⟩ ∧ Nonempty (SiegelFourier.HC (m.problem Q)) := by
  rw [compared]
  simp only [Input,he,↓reduceIte]

theorem outside (he : ¬ endpoint (m.problem (nativeFactors m u))) :
    Compared m u ↔ ∃ Q : m.Z.family.SiegelFactors,
      flag Q = ⟨k,u⟩ ∧ m.problem Q ∈ D.siegel := by
  rw [compared]
  simp only [Input,he,↓reduceIte]

theorem canonical (he : endpoint (m.problem (nativeFactors m u)))
    (H : SiegelFourier.HC (m.problem (nativeFactors m u))) : Compared m u :=
  (at_endpoint m u he).mpr ⟨_,rfl,⟨H⟩⟩

end BMSZ.Theory.SiegelRegistered
