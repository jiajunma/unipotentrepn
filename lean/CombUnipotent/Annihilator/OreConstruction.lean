import CombUnipotent.Annihilator.OrePowers
import CombUnipotent.Annihilator.OrePath
import CombUnipotent.Annihilator.Localized

/-! # Denominators for a locally nilpotent adjoint action -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module OreLocalization
open scoped Classical

namespace OrePowers
variable {A : Type} [Ring A]

/-- No regularity assumption on the element is required. -/
def ore (f : A) (h : ∀ x : A, ∃ k : ℕ, (fun z : A ↦ f*z-z*f)^[k] x = 0) :
    OreSet (Submonoid.powers f) where
  ore_right_cancel := weak_cancel f h (cancel f)
  oreDenom r s := (common_power f h (divide f) r s).choose
  oreNum r s := (common_power f h (divide f) r s).choose_spec.choose
  ore_eq r s := (common_power f h (divide f) r s).choose_spec.choose_spec

open Polynomial

theorem nil_of_path [Algebra ℂ A] {f x y : A} (e : AdPath f x y) :
    ∃ k : ℕ, (fun z : A ↦ f*z-z*f)^[k] x = 0 := by
  obtain ⟨p,rfl,_,hp⟩ := e
  refine ⟨p.natDegree+1,ad_from_finite_path f p.coeff ?_ _
    (coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _))⟩
  intro j
  rw [← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_add,Nat.cast_one]
  exact (AdPath.recurrence _ _).mp hp j

def root (D : LieData) (f : D.L) (n : ℕ) (hn : (LieAlgebra.ad ℂ D.L f)^n = 0) :
    OreSet (Submonoid.powers (D.gen f)) :=
  ore _ fun x ↦ by
    obtain ⟨y,hy⟩ := D.ad_path f n hn x
    exact nil_of_path hy

end OrePowers

end BMSZ.Counting.Continuation.AV
