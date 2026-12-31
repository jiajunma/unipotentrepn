import CombUnipotent.LeviExtension.PencilSpecialImage
import CombUnipotent.LeviExtension.PencilRankEntry
import CombUnipotent.LeviExtension.PencilRankRank
import CombUnipotent.Analysis.IntegralMarkOrbitExistence
import CombUnipotent.Orbit.ResidualForm

/-! # A support point of m must lie in the pencil rank points -/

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

/-- A support point of m must lie in the pencil rank points. -/
theorem pencil_special_negative (hr : Graded.Realizes Q κ) (hm : SYD.Over κ xs Q.gradingSignature m) (hv : v ∉ (orbitRanks Q xs).points) : m v = 0 := by
  by_contra hne
  have hsupp : v ∈ m.support := Finsupp.mem_support_iff.mpr hne
  rcases hm v hsupp with ⟨Y₀, hpoint, hTyped, hSig, hCols⟩
  have hTyped' : Typed κ (MYD.positive Y₀).unmark := by
    rw [MYD.positive_unmark Y₀]
    exact hTyped
  have hSig' : sig (MYD.positive Y₀).unmark = Q.gradingSignature := by
    rw [MYD.positive_unmark Y₀]
    exact hSig
  have hShape₀ : HasShape Y₀ xs := by
    intro j
    rw [hCols]
  have hShape' : HasShape (MYD.positive Y₀).unmark xs := by
    rw [MYD.positive_unmark Y₀]
    exact hShape₀
  obtain ⟨T₀, hTmem, hHasColumns, hFits⟩ :=
    Graded.columns (E := MYD.positive Y₀) hr hTyped' hSig' hShape'
  have hmemPoints : point Y₀ ∈ (orbitRanks Q xs).points :=
    pencil_rank_entry hTmem hHasColumns hFits
  apply hv
  rw [← hpoint]
  exact hmemPoints

end BMSZ.Theory.LeviExtension.Effective
