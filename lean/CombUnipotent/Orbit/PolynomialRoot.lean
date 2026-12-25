import CombUnipotent.Orbit.QuaternionicDeterminant

/-! # Polynomial square roots needed for isometric similarity

Lift across one linear factor, including repeated roots. For a real
unipotent operator all the factors are X-1, so the polynomial can be
chosen over the reals.
-/

noncomputable section

namespace BMSZ.Orbit.SquareRoot
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

theorem coefficient {a b p q r : K} (ha : a ≠ 0) (hb : b^2 = a)
    (h : q^2 - a = p*r) : ∃ c : K, r + 2*c*q + c^2*p = 0 := by
  by_cases hp : p = 0
  · have hq : q ≠ 0 := by
      intro hz
      rw [hz,hp,zero_pow (by decide),zero_mul,zero_sub,neg_eq_zero] at h
      exact ha h
    refine ⟨-r/(2*q),?_⟩
    rw [hp,mul_zero,add_zero]
    field_simp
    ring
  · refine ⟨(b-q)/p,?_⟩
    field_simp
    linear_combination hb - h

theorem lift {a b : K} {p q : K[X]} (ha : a ≠ 0) (hb : b^2 = a) (h : p ∣ q^2 - X) :
    ∃ s : K[X], (X - C a)*p ∣ s^2 - X := by
  obtain ⟨r,hr⟩ := h
  have hv := congrArg (Polynomial.eval a) hr
  rw [eval_sub,eval_pow,eval_X,eval_mul] at hv
  obtain ⟨c,hc⟩ := coefficient ha hb hv
  have hd : X - C a ∣ r + 2*C c*q + C c^2*p := by
    apply dvd_iff_isRoot.mpr
    simpa [IsRoot.def] using hc
  obtain ⟨u,hu⟩ := hd
  refine ⟨q+C c*p,u,?_⟩
  calc
    _ = (q^2-X) + p*(2*C c*q+C c^2*p) := by ring
    _ = p*(r+2*C c*q+C c^2*p) := by rw [hr]; ring
    _ = _ := by rw [hu]; ring

theorem complex {p : ℂ[X]} (hp : p.eval 0 ≠ 0) : ∃ q : ℂ[X], p ∣ q^2 - X := by
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  by_cases hz : p.natDegree = 0
  · obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp hz
    rw [eval_C] at hp
    exact ⟨0,(isUnit_C.mpr (isUnit_iff_ne_zero.mpr hp)).dvd⟩
  have hdeg : p.degree ≠ 0 := by rw [degree_eq_natDegree hn]; simpa
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p hdeg
  have ha' : a ≠ 0 := by rintro rfl; exact hp ha
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide)
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr ha
  have hr' : r.eval 0 ≠ 0 := by rw [hr,eval_mul] at hp; exact right_ne_zero_of_mul hp
  have hne : r ≠ 0 := by rintro rfl; simp at hr'
  have hlt : r.natDegree < p.natDegree := by
    rw [hr,natDegree_mul (X_sub_C_ne_zero _) hne,natDegree_X_sub_C]; omega
  obtain ⟨q,hq⟩ := complex hr'
  rw [hr]
  exact lift ha' hb hq
termination_by p.natDegree

theorem unipotent (m : ℕ) : ∃ q : K[X], (X-1)^m ∣ q^2-X := by
  induction m with
  | zero => exact ⟨1,by simp⟩
  | succ m ih =>
    obtain ⟨q,hq⟩ := ih
    rw [pow_succ']
    simpa only [map_one] using lift (a := (1 : K)) (b := 1) one_ne_zero (one_pow _) hq

end BMSZ.Orbit.SquareRoot
