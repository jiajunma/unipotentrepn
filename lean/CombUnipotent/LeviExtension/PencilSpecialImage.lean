import CombUnipotent.LeviExtension.PencilSpecialEntry
import CombUnipotent.LeviExtension.PencilRankEntry
import CombUnipotent.LeviExtension.PencilRankRank
import CombUnipotent.Analysis.IntegralMarkOrbitExistence
import CombUnipotent.Orbit.ResidualForm

/-! # Support points come from pencil column matrices -/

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

/-- Support points come from pencil column matrices. -/
theorem pencil_special_image (hr : Graded.Realizes Q κ) (hm : SYD.Over κ xs Q.gradingSignature m) :
    m.support ⊆ (orbitRanks Q xs).points := by
  intro v hv
  unfold SYD.Over at hm
  rcases hm v hv with ⟨Y, hY, hτ, hσ, hc⟩
  have ht : Typed κ (MYD.positive Y).unmark := by
    rw [MYD.positive_unmark Y]
    exact hτ
  have hs : sig (MYD.positive Y).unmark = Q.gradingSignature := by
    rw [MYD.positive_unmark Y]
    exact hσ
  have hp : HasShape (MYD.positive Y).unmark xs := by
    rw [MYD.positive_unmark Y]
    intro n
    rw [hc]
  obtain ⟨T', hT'p, hT'cols, hT'fits⟩ :=
    Graded.columns (E := MYD.positive Y) hr ht hs hp
  have hmem : point Y ∈ (orbitRanks Q xs).points :=
    pencil_rank_entry hT'p hT'cols hT'fits
  rw [← hY]
  exact hmem

end BMSZ.Theory.LeviExtension.Effective
