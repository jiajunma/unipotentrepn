import CombUnipotent.LeviExtension.PencilRankWitness
import CombUnipotent.LeviExtension.PencilRankEntry
import CombUnipotent.LeviExtension.PencilLimitOrbit
import CombUnipotent.Analysis.IntegralCycleOrbitRanks

/-! # Specialize the pencil limit witness and apply the rank-entry criterion -/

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

/-- Specialize the pencil limit witness and apply the rank-entry criterion. -/
theorem pencil_rank_image
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hn : 2 ≤ xs.sum)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (hu : first (cols Y) = first (momentDescent xs j))
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0) (ht : T ∈ Q.p)
    (hc : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D)
    (ha : c ∈ choices ξ.dual (kappa ξ xs.sum j) Y)
    (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c)) :
    point Y ∈ (orbitRanks hE.adapted.space (cols Y)).points := by
  obtain ⟨L, Z, hL, hZ, h₁, h₂, hB⟩ :=
    pencil_limit_orbit hE s h hp hn hy hu hk hr ht hc hf ha he
  obtain ⟨y, hy_mem, hnil, hy_fit, hy_cols, hlast⟩ := hB L (Or.inl rfl)
  exact pencil_rank_entry (V := middle Q E) (Q := hE.adapted.space) (T := y)
    (xs := cols Y) (Y := Y) hy_mem hy_cols hy_fit

end BMSZ.Theory.LeviExtension.Effective
