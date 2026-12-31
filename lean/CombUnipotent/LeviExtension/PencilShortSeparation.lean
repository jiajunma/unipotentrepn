import CombUnipotent.LeviExtension.PencilPlaneDiagonal
import CombUnipotent.LeviExtension.PencilCommutatorSeparation
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The plane action gives commutator separation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The plane action gives commutator separation. -/
theorem pencil_short_separation (T : End ℂ V) (u v : V) (he : Q.ε = 1) (ht : T ∈ Q.p) (hu : T u = 0) (hv : T v = 0) (hx : Q.B u u = 0) (hy : Q.B v v = 0) (hp : Q.B u v = 1) :
    ∀ Z : End ℂ V, (((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) - (-((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V))) ≠ ⁅Z, T⁆ := by
  let A : End ℂ V := (Q.B v).smulRight u - (Q.B u).smulRight v
  have hAu : A u = u := by
    simpa [A] using (pencil_plane_diagonal u v he hx hy hp).1
  have hb : Q.B u v ≠ 0 := by
    rw [hp]
    exact one_ne_zero
  have h2 : (2 : ℂ) • u = u + u := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  have ha : (A - (-A)) u = (2 : ℂ) • u := by
    calc
      (A - (-A)) u = A u - (-A) u := by simp
      _ = u - (-u) := by simp [hAu]
      _ = u + u := by abel
      _ = (2 : ℂ) • u := h2.symm
  change ∀ Z : End ℂ V, A - (-A) ≠ ⁅Z, T⁆
  exact pencil_commutator_separation T A (-A) u v ht.1 hu hv hb ha

end BMSZ.Theory.LeviExtension.Effective
