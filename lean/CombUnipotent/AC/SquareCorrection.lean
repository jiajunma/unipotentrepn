import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-! # Correct algebra maps along a family of derivations modulo a square-zero ideal -/

noncomputable section

namespace BMSZ.AC.Submersion
open Algebra
open scoped Classical

variable {K R A B ι : Type} [Field K] [CommRing R] [CommRing A] [CommRing B]
  [Fintype ι]

variable [Algebra K A] [Algebra K B]
  (D : ι → Derivation K A A) (v : A →ₐ[K] B) (e : ι → B) (I : Ideal B)

def errorTerm (a : A) : B := ∑ i, e i * v (D i a)

theorem error_mem (he : ∀ i, e i ∈ I) (a : A) : errorTerm D v e a ∈ I :=
  I.sum_mem fun i _ ↦ Ideal.mul_mem_right _ _ (he i)

theorem error_product (a b : A) :
    errorTerm D v e (a*b) = v a * errorTerm D v e b + v b * errorTerm D v e a := by
  simp only [errorTerm,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Lifting a map on a smooth ambient algebra permits corrections in
square-zero directions without changing its reduction. -/
def adjust (hI : I ^ 2 = ⊥) (he : ∀ i, e i ∈ I) : A →ₐ[K] B where
  toFun a := v a + errorTerm D v e a
  map_zero' := by simp [errorTerm]
  map_one' := by simp [errorTerm]
  map_add' a b := by
    simp only [errorTerm,map_add,mul_add,Finset.sum_add_distrib]
    ring
  map_mul' a b := by
    have h : errorTerm D v e a * errorTerm D v e b = 0 := by
      have h := Ideal.mul_mem_mul (error_mem D v e I he a) (error_mem D v e I he b)
      rwa [← pow_two,hI,Ideal.mem_bot] at h
    rw [map_mul,error_product,add_mul,mul_add,mul_add,h]
    ring
  commutes' c := by simp [errorTerm,Derivation.map_algebraMap]

theorem reduction (hI : I ^ 2 = ⊥) (he : ∀ i, e i ∈ I) (a : A) :
    Ideal.Quotient.mk I (adjust D v e I hI he a) = Ideal.Quotient.mk I (v a) := by
  change Ideal.Quotient.mk I (v a + errorTerm D v e a) = _
  rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (error_mem D v e I he a),add_zero]

theorem coordinate (hI : I ^ 2 = ⊥) (he : ∀ i, e i ∈ I) (a : A) (j : ι)
    (ha : ∀ i, D i a = if j = i then 1 else 0) :
    adjust D v e I hI he a = v a + e j := by
  change v a + errorTerm D v e a = _
  simp [errorTerm,ha]

end BMSZ.AC.Submersion
