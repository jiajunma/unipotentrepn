import CombUnipotent.LeviExtension.ClosedPointExistence
import CombUnipotent.LeviExtension.FibreRationalPoint
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # A closed point on the quotient separates the kernel from a -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {A B Ω : Type} [CommRing A] [CommRing B] [Field Ω]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ Ω]
    (x : A →ₐ[ℂ] Ω) (a : A)

/-- A closed point on the quotient separates the kernel from a. -/
theorem closed_point_kernel [Algebra.FiniteType ℂ A] (ha : x a ≠ 0) :
    ∃ z : A →ₐ[ℂ] ℂ, (∀ t : A, x t = 0 → z t = 0) ∧ z a ≠ 0 := by
  let P : Ideal A := RingHom.ker x.toRingHom
  let C := A ⧸ P
  let q : A →ₐ[ℂ] C := Ideal.Quotient.mkₐ ℂ P
  have hq_surj : Function.Surjective q := by
    intro c
    obtain ⟨t, ht⟩ := (Ideal.Quotient.mk_surjective (I := P)) c
    exact ⟨t, ht⟩
  letI : Algebra.FiniteType ℂ C :=
    Algebra.FiniteType.of_surjective q hq_surj
  let f : C →+* Ω :=
    Ideal.Quotient.lift P x.toRingHom (by
      intro t ht
      exact ht)
  have hf_q (t : A) : f (q t) = x t := by
    rfl
  let xbar : C →ₐ[ℂ] Ω :=
    { toRingHom := f
      commutes' := by
        intro c
        change f (algebraMap ℂ C c) = algebraMap ℂ Ω c
        have hc : q (algebraMap ℂ A c) = algebraMap ℂ C c := q.commutes c
        rw [← hc, hf_q]
        exact x.commutes c }
  let ā : C := q a
  have hxbar : xbar ā ≠ 0 := by
    change f (q a) ≠ 0
    rw [hf_q]
    exact ha
  obtain ⟨z₀, hz₀⟩ := closed_point_existence (x := xbar) (a := ā) hxbar
  refine ⟨z₀.comp q, ?_, ?_⟩
  · intro t ht
    have hqt : q t = 0 := by
      apply (Ideal.Quotient.eq_zero_iff_mem).2
      simpa [P] using ht
    change z₀ (q t) = 0
    rw [hqt, map_zero]
  · change z₀ (q a) ≠ 0
    exact hz₀

end BMSZ.Theory.LeviExtension.Effective
