import CombUnipotent.LeviExtension.PencilLimitOrbit
import CombUnipotent.Analysis.IntegralCycleOrbitRanks

/-! # The limiting pencil supplies the required adapted-space witness -/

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

/-- The limiting pencil supplies the required adapted-space witness. -/
theorem pencil_rank_witness
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hn : 2 ≤ xs.sum)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (hu : first (cols Y) = first (momentDescent xs j))
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0) (ht : T ∈ Q.p)
    (hc : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D)
    (ha : c ∈ choices ξ.dual (kappa ξ xs.sum j) Y)
    (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c)) :
    ∃ x : End ℂ (middle Q E), x ∈ hE.adapted.space.p ∧ HasColumns x (cols Y) ∧
      Fits hE.adapted.space x (MYD.positive Y) := by
  obtain ⟨L, Z, hL, hZ, h₁, h₂, hlast⟩ :=
    pencil_limit_orbit hE s h hp hn hy hu hk hr ht hc hf ha he
  obtain ⟨y, hy, hnil, hfits, hcols, hz⟩ := hlast L (Or.inl rfl)
  exact ⟨y, hy, hcols, hfits⟩

end BMSZ.Theory.LeviExtension.Effective
