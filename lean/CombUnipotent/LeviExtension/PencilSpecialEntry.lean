import CombUnipotent.LeviExtension.PencilRankEntry
import CombUnipotent.LeviExtension.PencilRankRank
import CombUnipotent.Analysis.IntegralMarkOrbitExistence
import CombUnipotent.Orbit.ResidualForm

/-! # Special pencil entries give the required point membership -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.Orbit.Isotropic BMSZ.Orbit.Levi
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {κ : Kind} {v : SYD.Point}
    {T : End ℂ V} {D : ILS} {Y : SYD}
    {k i n : ℕ} {m : SYD.Cycle}

/-- Special pencil entries give the required point membership. -/
theorem pencil_special_entry (hr : Graded.Realizes Q κ) (ht : Typed κ Y) (hs : sig Y = Q.gradingSignature) (hc : cols Y = xs) :
    point Y ∈ (orbitRanks Q xs).points := by
  have hE : (MYD.positive Y).unmark = Y := MYD.positive_unmark Y
  have htE : Typed κ (MYD.positive Y).unmark := by
    rw [hE]
    exact ht
  have hsE : sig (MYD.positive Y).unmark = Q.gradingSignature := by
    rw [hE]
    exact hs
  have hshapeY : HasShape Y xs := by
    intro r
    rw [hc]
  have hpE : HasShape (MYD.positive Y).unmark xs := by
    rw [hE]
    exact hshapeY
  obtain ⟨T₀, hT₀p, hT₀cols, hT₀fits⟩ :=
    Graded.columns (E := MYD.positive Y) hr htE hsE hpE
  exact pencil_rank_entry hT₀p hT₀cols hT₀fits

end BMSZ.Theory.LeviExtension.Effective
