import CombUnipotent.LeviExtension.PencilLimitDeformation
import CombUnipotent.LeviExtension.PencilLimitRange
import CombUnipotent.LeviExtension.PencilLimitWitness
import CombUnipotent.LeviExtension.PencilLimitRealization
import CombUnipotent.LeviExtension.PencilLimitMatrix

/-! # Every middle orbit of a permitted doubled term -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD} {c : Signs}
    {xs : DualPart} {j : ℕ}
    {E : Submodule ℂ V} (hE : Isotropic Q E)
    {G : Type} [Group G] (s : Cover G Q)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Every middle orbit of a permitted doubled term -/
theorem pencil_limit_orbit
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hn : 2 ≤ xs.sum)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (hu : first (cols Y) = first (momentDescent xs j))
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0) (ht : T ∈ Q.p)
    (hc : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D)
    (ha : c ∈ choices ξ.dual (kappa ξ xs.sum j) Y)
    (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c)) :
    ∃ L Z : End ℂ V, L ∈ Q.p ∧ Z ∈ Q.p ∧ ((exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y)) = false → L = 0) ∧
      ((exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y)) = true → ∀ W : End ℂ V, L - (-L) ≠ ⁅W,T⁆ ∧ -L - L ≠ ⁅W,T⁆) ∧
      ∀ B : End ℂ V, B = L ∨ B = -L →
      ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ IsNilpotent y ∧
        Fits hE.adapted.space y (MYD.positive Y) ∧ HasColumns y (cols Y) ∧
        ∀ z : ℂ, z ≠ 0 → ∃ g : G, T + z • B + z ^ 2 • Z = total hE s g z y := by
  have hs := pencil_limit_witness hy he
  have hg := pencil_limit_range h hp hu
  obtain ⟨L, Z, hL, hZ, hfalse, htrue, hpencil⟩ :=
    pencil_limit_deformation hE s h hp hn hy hu hk hr ht hc hf hs
  refine ⟨L, Z, hL, hZ, hfalse, htrue, ?_⟩
  intro B hB
  obtain ⟨y, hy_mem, hy_nil, hdim, htotal⟩ := hpencil B hB
  have hfit : Fits hE.adapted.space y (MYD.positive Y) :=
    pencil_limit_realization hy hg ha he hf hdim
  have hcols : HasColumns y (cols Y) :=
    pencil_limit_matrix hy_mem hy_nil hfit
  exact ⟨y, hy_mem, hy_nil, hfit, hcols, htotal⟩

end BMSZ.Theory.LeviExtension.Effective
