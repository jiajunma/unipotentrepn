import CombUnipotent.LeviExtension.PencilRankImage
import CombUnipotent.LeviExtension.PencilRankOrbit
import CombUnipotent.LeviExtension.PencilLimitOrbit
import CombUnipotent.Analysis.IntegralCycleOrbitRanks

/-! # The adapted orbit-rank matrix has the required membership and properties -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment.Cycle
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD} {c : Signs}
    {xs : DualPart} {j : ℕ}
    {E : Submodule ℂ V} (hE : Isotropic Q E)
    {G : Type} [Group G] (s : Cover G Q)
include s

/-- The adapted orbit-rank matrix has the required membership and properties. -/
theorem pencil_rank_matrix
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hn : 2 ≤ xs.sum)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (hu : first (cols Y) = first (momentDescent xs j))
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0) (ht : T ∈ Q.p)
    (hc : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D)
    (ha : c ∈ choices ξ.dual (kappa ξ xs.sum j) Y)
    (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c)) :
    point Y ∈ (orbitRanks hE.adapted.space (cols Y)).points ∧
      (orbitRanks hE.adapted.space (cols Y)).matrix (point Y) ∈ hE.adapted.space.p ∧
      IsNilpotent ((orbitRanks hE.adapted.space (cols Y)).matrix (point Y)) ∧
      Fits hE.adapted.space ((orbitRanks hE.adapted.space (cols Y)).matrix (point Y)) (MYD.positive Y) := by
  obtain ⟨L, Z, -, -, -, -, hB⟩ :=
    pencil_limit_orbit hE s h hp hn hy hu hk hr ht hc hf ha he
  obtain ⟨y, hmem, -, hfit, hcols, -⟩ := hB L (Or.inl rfl)
  have hv : point Y ∈ (orbitRanks hE.adapted.space (cols Y)).points := by
    apply pencil_rank_entry (Q := hE.adapted.space) (T := y)
      (xs := cols Y) (Y := Y)
    all_goals assumption
  have hM :
      (orbitRanks hE.adapted.space (cols Y)).matrix (point Y) ∈
          hE.adapted.space.p ∧
        HasColumns ((orbitRanks hE.adapted.space (cols Y)).matrix (point Y))
          (cols Y) ∧
        Fits hE.adapted.space
          ((orbitRanks hE.adapted.space (cols Y)).matrix (point Y))
          (MYD.positive Y) := by
    apply pencil_rank_orbit (Q := hE.adapted.space) (xs := cols Y) (Y := Y)
    all_goals assumption
  obtain ⟨hMp, hMcols, hMfit⟩ := hM
  exact ⟨hv, hMp, hMcols.nilpotent, hMfit⟩

end BMSZ.Theory.LeviExtension.Effective
