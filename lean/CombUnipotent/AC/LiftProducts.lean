import CombUnipotent.AC.LaurentEquiv
import Mathlib.Algebra.MvPolynomial.Basic

/-! # Products of independent lifts for a single target polynomial -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
open Filtered
variable {F : Levels k U} {J : Levels k V}

variable {a : G → End k U} {X : I → End k U}
  {p : U →ₗ[k] V} {t Q R : End k U} {P S : End k V}

theorem Lift.add (h : Lift a t p X Q P) (h' : Lift a t p X R S) :
    Lift a t p X (Q + R) (P + S) := by
  constructor
  · intro g u; rw [LinearMap.add_apply,h.compact,h'.compact,LinearMap.add_apply,map_add]
  · intro u; rw [LinearMap.add_apply,h.shift,h'.shift,LinearMap.add_apply,map_add]
  · intro u; rw [LinearMap.add_apply,map_add,h.reduce,h'.reduce,LinearMap.add_apply]
  intro i u; rw [LinearMap.add_apply,h.move,h'.move,LinearMap.add_apply,map_add]

theorem Lift.mul (h : Lift a t p X Q P) (h' : Lift a t p X R S) :
    Lift a t p X (Q * R) (P * S) := by
  constructor
  · intro g u; rw [mul_apply_eq_comp,h'.compact,h.compact,mul_apply_eq_comp]
  · intro u; rw [mul_apply_eq_comp,h'.shift,h.shift,mul_apply_eq_comp]
  · intro u; rw [mul_apply_eq_comp,h.reduce,h'.reduce,mul_apply_eq_comp]
  intro i u; rw [mul_apply_eq_comp,h'.move,h.move,mul_apply_eq_comp]

theorem Lift.scalar (c : k) : Lift a t p X (c • 1) (c • 1) := by
  constructor <;> intros <;> simp

variable {B ν : Type} [CommRing B] [Algebra k B] [Module B V]
  [IsScalarTower k B V]

theorem scalar_power (r : B) (n : ℕ) (v : V) :
    ((r • (1 : End k V)) ^ n) v = r ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_smul]
    rfl

theorem clears_scalar {D : I → End k V} {r : B}
    (h : ∀ z, first D z = 0 → ∃ n : ℕ, r ^ n • z ∈ (second D).range) :
    Clears D (r • 1) := by
  intro z hz
  obtain ⟨n,hn⟩ := h z hz
  refine ⟨n,?_⟩
  have e : tuple I ((r • (1 : End k V)) ^ n) z = r ^ n • z := by
    ext i
    exact scalar_power r n (z i)
  rwa [e]

open MvPolynomial

theorem lift_polynomial (φ : MvPolynomial ν k →ₐ[k] B)
    (h : ∀ i, ∃ A, Lift a t p X A (φ (MvPolynomial.X i) • 1)) (q : MvPolynomial ν k) :
    ∃ A, Lift a t p X A (φ q • 1) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes]
    have e : (algebraMap k B c) • (1 : End k V) = c • (1 : End k V) := by
      ext y; exact IsScalarTower.algebraMap_smul B c y
    rw [e]
    exact ⟨_,Lift.scalar c⟩
  | add _ _ hx hy =>
    obtain ⟨A,ha⟩ := hx
    obtain ⟨C,hc⟩ := hy
    rw [map_add,add_smul]
    exact ⟨_,ha.add hc⟩
  | mul_X q i hq =>
    obtain ⟨A,ha⟩ := hq
    obtain ⟨C,hc⟩ := h i
    have e : φ (q * MvPolynomial.X i) • (1 : End k V) =
        (φ q • (1 : End k V)) * (φ (MvPolynomial.X i) • (1 : End k V)) := by
      ext y
      rw [map_mul]
      exact mul_smul _ _ _
    rw [e]
    exact ⟨_,ha.mul hc⟩

end BMSZ.AC.Relative
