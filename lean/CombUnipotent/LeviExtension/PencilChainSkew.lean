import CombUnipotent.LeviExtension.PencilChainLeft
import CombUnipotent.LeviExtension.PencilChainRight
import CombUnipotent.LeviExtension.PencilChainMatrix
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Reflected chain lifts cancel in the string pairing -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (Q : ClassicalSpace V) (i : Fin n) (z : ℂ)

/-- Reflected chain lifts cancel in the string pairing. -/
theorem pencil_chain_skew {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (Q : ClassicalSpace V) (i : Fin n) :
    pencilChainMatrix i ∈ (space Q n).g := by
  change ∀ x y : Fin (n + 1) → V,
    pairing Q n (pencilChainMatrix i x) y +
      pairing Q n x (pencilChainMatrix i y) = 0
  intro x y
  have hadd_left (u v y' : Fin (n + 1) → V) :
      pairing Q n (u + v) y' = pairing Q n u y' + pairing Q n v y' := by
    simp only [pairing_apply, Pi.add_apply, map_add, LinearMap.add_apply, mul_add,
      Finset.sum_add_distrib]
  have hadd_right (u v y' : Fin (n + 1) → V) :
      pairing Q n y' (u + v) = pairing Q n y' u + pairing Q n y' v := by
    simp only [pairing_apply, Pi.add_apply, map_add, LinearMap.add_apply, mul_add,
      Finset.sum_add_distrib]
  have hsmul_left (s : ℂ) (u y' : Fin (n + 1) → V) :
      pairing Q n (s • u) y' = s * pairing Q n u y' := by
    simp only [pairing_apply, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    all_goals
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
  have hsmul_right (s : ℂ) (u y' : Fin (n + 1) → V) :
      pairing Q n y' (s • u) = s * pairing Q n y' u := by
    simp only [pairing_apply, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    all_goals
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
  have hc (j : Fin n) :
      pairing Q n (pencilChainLift j x) y +
        pairing Q n x (pencilChainLift j.rev y) = 0 := by
    rw [pencil_chain_left (Q := Q) (i := j) x y,
      pencil_chain_right (Q := Q) (i := j) x y, StringSpace.step j]
    ring
  have h1 :
      pairing Q n (pencilChainLift i x) y +
        pairing Q n x (pencilChainLift i.rev y) = 0 := hc i
  have h2 :
      pairing Q n (pencilChainLift i.rev x) y +
        pairing Q n x (pencilChainLift i y) = 0 := by
    simpa using hc i.rev
  have hMleft :
      pairing Q n (pencilChainMatrix i x) y =
        (1 / 2 : ℂ) *
          (pairing Q n (pencilChainLift i x) y +
            pairing Q n (pencilChainLift i.rev x) y) := by
    have hx : pencilChainMatrix i x =
        (1 / 2 : ℂ) • (pencilChainLift i x + pencilChainLift i.rev x) := by
      simp [pencilChainMatrix]
    rw [hx, hsmul_left, hadd_left]
  have hMright :
      pairing Q n x (pencilChainMatrix i y) =
        (1 / 2 : ℂ) *
          (pairing Q n x (pencilChainLift i y) +
            pairing Q n x (pencilChainLift i.rev y)) := by
    have hy : pencilChainMatrix i y =
        (1 / 2 : ℂ) • (pencilChainLift i y + pencilChainLift i.rev y) := by
      simp [pencilChainMatrix]
    rw [hy, hsmul_right, hadd_right]
  rw [hMleft, hMright]
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2

end BMSZ.Theory.LeviExtension.Effective
