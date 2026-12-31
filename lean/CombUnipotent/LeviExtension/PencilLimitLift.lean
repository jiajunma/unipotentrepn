import CombUnipotent.LeviExtension.PencilLimitOrbit
import CombUnipotent.LeviExtension.PencilLimitSeparation
import CombUnipotent.LeviExtension.PencilLimitNegative
import CombUnipotent.LeviExtension.PencilLimitClosed
import CombUnipotent.LeviExtension.PencilLimitSection
import CombUnipotent.LeviExtension.PencilBranchFixed

/-! # Regular separated branches from one inducing representative -/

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
    (H : Subgroup G)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Regular separated branches from one inducing representative -/
theorem pencil_limit_lift
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hn : 2 ≤ xs.sum)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (hu : first (cols Y) = first (momentDescent xs j))
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0) (ht : T ∈ Q.p)
    (hc : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D)
    (ha : c ∈ choices ξ.dual (kappa ξ xs.sum j) Y)
    (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c))
    {x : End ℂ (middle Q E)} (hx : x ∈ hE.adapted.space.p) (hnx : IsNilpotent x) (hfx : Fits hE.adapted.space x (MYD.positive Y)) :
    ∃ (Λ : Type) (_ : Fintype Λ)
      (A : Λ → End ℂ V) (R : Λ → ℂ → End ℂ V),
      Fintype.card Λ = (if exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) then 2 else 1) ∧
      (∀ i, A i ∈ Q.p) ∧
      (∀ i, regular_vector (LinearEquiv.funUnique Unit ℂ ℂ).symm (R i)) ∧
      (∀ i, near_zero (LinearEquiv.funUnique Unit ℂ ℂ).symm (fun z ↦ R i z ∈ Q.p)) ∧
      (∀ i, near_zero (LinearEquiv.funUnique Unit ℂ ℂ).symm (fun z ↦ z ≠ 0 →
        ∃ (k : G) (u : H), T + z • A i + z^2 • R i z =
          (s.rep k).conj (z • grading hE + (s.rep u.val).conj (middleLift hE x)))) ∧
      ∀ i j, i ≠ j → ∀ Z : End ℂ V, A i - A j ≠ ⁅Z,T⁆ := by
  obtain ⟨L, Z, hL, hZ, h0, hsep, hpath⟩ :=
    pencil_limit_orbit hE s h hp hn hy hu hk hr ht hc hf ha he
  obtain ⟨Λ, inst, A, hcard, hA, hne⟩ :=
    pencil_limit_separation (Q := Q) _ hsep
  letI := inst
  refine ⟨Λ, inst, A, (fun _ _ => Z), hcard, ?_, ?_, ?_, ?_, hne⟩
  · intro i
    exact pencil_limit_negative hL (A i) (hA i)
  · intro i
    exact (pencil_limit_closed hZ).1
  · intro i
    exact (pencil_limit_closed hZ).2
  · intro i
    obtain ⟨y, hm, hny, hfy, _, hfam⟩ := hpath (A i) (hA i)
    exact pencil_limit_section hE s H x
      (pencil_branch_fixed hE s hx hnx hfx hm hny hfy hfam)

end BMSZ.Theory.LeviExtension.Effective
