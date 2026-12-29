import CombUnipotent.CountingProof.UnitarySpace
import CombUnipotent.CountingProof.VolumeExistence
import CombUnipotent.CountingProof.OrientedClass

/-! # Positive and negative coordinates of the real symplectic space

Conjugation interchanges the two halves. Multiplying the signed
Hermitian form evaluated at (x,Jy) by minus i recovers the alternating
form with the phase of Counting §6.1. This also identifies the original
symplectic space of a given rank.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open BMSZ.Counting.Standard Module

abbrev balanced (n : ℕ) : GroupLabel := (false, (n,n))

variable {n : ℕ}

def exchange (n : ℕ) : V (balanced n) →ₗ⋆[ℂ] V (balanced n) where
  toFun v i := conj (v i.swap)
  map_add' x y := by ext; simp
  map_smul' a v := by ext; simp

theorem exchange_square (v : V (balanced n)) : exchange n (exchange n v) = v := by
  funext i
  simp [exchange]

theorem exchange_cont (n : ℕ) : Continuous (exchange n) := by
  exact continuous_pi fun i ↦ continuous_star.comp (continuous_apply i.swap)

theorem exchange_form (v w : V (balanced n)) :
    Q (balanced n) (exchange n v) (exchange n w) = -conj (Q (balanced n) v w) := by
  simp [Q, Fintype.sum_sum_type, exchange, Covariant.sign, Finset.sum_neg_distrib]

def alternating (n : ℕ) : LinearMap.BilinForm ℂ (V (balanced n)) :=
  let H := (signatureSpace (balanced n)).form
  LinearMap.mk₂ ℂ (fun v w ↦ -Complex.I * H.B v (exchange n w))
    (by intro v v' w; rw [H.add, mul_add])
    (by intro a v w; rw [H.smul, smul_eq_mul, mul_left_comm])
    (by intro v w w'; rw [map_add, H.add_right, mul_add])
    (by intro a v w; rw [map_smulₛₗ, H.smul_right, starRingEnd_self_apply,
      smul_eq_mul, mul_left_comm])

theorem alternating_apply (v w : V (balanced n)) :
    alternating n v w = -Complex.I * Q (balanced n) v (exchange n w) := rfl

theorem alternating_swap (v w : V (balanced n)) : alternating n w v = -alternating n v w := by
  have e := exchange_form (exchange n w) v
  rw [exchange_square] at e
  have h : conj (Q (balanced n) (exchange n w) v) = Q (balanced n) v (exchange n w) :=
    (signatureSpace (balanced n)).form.herm _ _
  rw [alternating_apply, alternating_apply, e, h, mul_neg]

theorem alternating_real (v w : V (balanced n)) :
    alternating n (exchange n v) (exchange n w) = conj (alternating n v w) := by
  rw [alternating_apply, alternating_apply, exchange_form, map_mul, map_neg, Complex.conj_I]
  ring

theorem alternating_regular (n : ℕ) : (alternating n).Nondegenerate := by
  have h (v : V (balanced n)) (hv : ∀ w, alternating n v w = 0) : v = 0 := by
    apply (signatureSpace (balanced n)).regular
    intro w
    have e := hv (exchange n w)
    rw [alternating_apply, exchange_square] at e
    exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  refine ⟨h, fun w hw ↦ h w fun v ↦ ?_⟩
  rw [alternating_swap, hw, neg_zero]

def symplecticForm (n : ℕ) : FormSpace .M (V (balanced n)) where
  B := alternating n
  J := exchange n
  regular := alternating_regular n
  swap x y := by rw [alternating_swap]; exact (neg_one_mul _).symm
  square x := by rw [exchange_square]; exact (one_smul ℂ x).symm
  real := alternating_real

def symplecticSpace (n : ℕ) : ClassicalData .M (V (balanced n)) :=
  (symplecticForm n).orient

theorem symplectic_hermitian (n : ℕ) :
    (symplecticSpace n).form = (signatureSpace (balanced n)).form := by
  have ext (H K : Hermitian (V (balanced n))) (h : H.B = K.B) : H = K := by
    cases H
    cases K
    congr
  apply ext
  funext v w
  change BMSZ.ClassicalSpace.phase (dot .M) * alternating n v (exchange n w) = Q _ v w
  rw [alternating_apply, exchange_square]
  norm_num [dot, oddFree, BMSZ.ClassicalSpace.phase, ← mul_assoc]

theorem symplectic_indices (n : ℕ) : (symplecticSpace n).form.indices ⊤ = (n,n) := by
  rw [symplectic_hermitian, signature_indices]

theorem symplectic_coordinates {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (Y : ClassicalData .M W) (n : ℕ) :
    (∃ e, (symplecticSpace n).Preserves Y e) ↔ finrank ℂ W = 2*n := by
  rw [ClassicalData.classify, symplectic_indices]
  have h : (Y.form.indices ⊤).1 = (Y.form.indices ⊤).2 := Y.allowed
  have hd := Y.dimension
  rw [Prod.ext_iff]
  simp only
  omega

end BMSZ.Counting.Metaplectic
