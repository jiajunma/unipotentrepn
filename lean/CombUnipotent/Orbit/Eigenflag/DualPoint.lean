import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Ideal.Operations

/-! # Dual-number points and the cotangent test -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open TrivSqZeroExt

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

/-- Injectivity of the map on tangent vectors at a rational point.
The two vectors are algebra maps into the dual numbers. -/
def tangent_injective (p : B →ₐ[K] K) (f : A →ₐ[K] B) : Prop :=
  ∀ (u v : B →ₐ[K] TrivSqZeroExt K K),
    (∀ b, (u b).fst = p b) → (∀ b, (v b).fst = p b) → u.comp f = v.comp f → u = v

/-- A linear form killing the square of the point ideal
defines a tangent vector by first removing constants. -/
def dual_point (p : B →ₐ[K] K) (l : Module.Dual K B)
    (hl : ∀ z ∈ RingHom.ker p.toRingHom ^ 2, l z = 0) :
    B →ₐ[K] TrivSqZeroExt K K where
  toFun b := (p b, l (b - algebraMap K B (p b)))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add p _ _
    · change l _ = l (x - algebraMap K B (p x)) + l (y - algebraMap K B (p y))
      rw [map_add p,map_add,add_sub_add_comm,map_add]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul p _ _
    · have hp (b : B) : b - algebraMap K B (p b) ∈ RingHom.ker p.toRingHom := by
        simp [RingHom.mem_ker]
      have e := hl _ (show (x - algebraMap K B (p x)) * (y - algebraMap K B (p y)) ∈
        RingHom.ker p.toRingHom ^ 2 from by rw [sq]; exact Ideal.mul_mem_mul (hp x) (hp y))
      change l _ = p x • l (y - algebraMap K B (p y)) + l (x - algebraMap K B (p x)) * p y
      rw [mul_comm _ (p y),← smul_eq_mul (p y),← map_smul,← map_smul,← map_add]
      rw [← sub_eq_zero,← map_sub]
      convert e using 2
      rw [map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]
      ring
  commutes' r := by
    apply TrivSqZeroExt.ext <;> simp [algebraMap_eq_inl]

end BMSZ.Orbit.Eigenflag
