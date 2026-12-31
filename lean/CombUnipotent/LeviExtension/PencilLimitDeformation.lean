import CombUnipotent.LeviExtension.PencilFibreTangent
import CombUnipotent.LeviExtension.PencilLimitDimension
import CombUnipotent.LeviExtension.PencilLimitAmbient

/-! # Two punctured realizations in the good doubling -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ}
    {E : Submodule ℂ V} (hE : Isotropic Q E)
    {G : Type} [Group G] (s : Cover G Q)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Two punctured realizations in the good doubling -/
theorem pencil_limit_deformation
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hn : 2 ≤ xs.sum)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (hu : first (cols Y) = first (momentDescent xs j))
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0) (ht : T ∈ Q.p)
    (hc : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D)
    (hs : exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true → value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1) :
    ∃ L Z : End ℂ V, L ∈ Q.p ∧ Z ∈ Q.p ∧ ((exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y)) = false → L = 0) ∧
      ((exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y)) = true → ∀ W : End ℂ V, L - (-L) ≠ ⁅W,T⁆ ∧ -L - L ≠ ⁅W,T⁆) ∧
      ∀ B : End ℂ V, B = L ∨ B = -L →
      ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ IsNilpotent y ∧
        (∀ (n : ℕ) (a : ℂ), finrank ℂ (hE.adapted.space.kernelEndPiece y n a) =
          finrank ℂ (Q.kernelEndPiece T (n+2) a) +
          (if n = 0 ∧ (exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y)) = false then finrank ℂ (Q.kernelEndPiece T 0 a) else 0)) ∧
        ∀ z : ℂ, z ≠ 0 → ∃ g : G, T + z • B + z ^ 2 • Z = total hE s g z y := by
  exact pencil_fibre_tangent
    (exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y))
    hE s hr ht hc.nilpotent hf
    ((pencil_limit_dimension h hp hn hu hc).trans hk.symm)
    (pencil_limit_ambient h hp hn hy hu hr hs)

end BMSZ.Theory.LeviExtension.Effective
