import CombUnipotent.Analysis.IntegralJacobianFrame
import Mathlib.RingTheory.Nullstellensatz

/-! # Affine reducedness on a principal open set by pointwise tangent lifts -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Jacobian
open Module LinearMap MvPolynomial

variable {ι : Type*} {I : Ideal (MvPolynomial ι ℂ)} {x : ι → ℂ}

open OrbitFibre

variable [Fintype ι]

theorem Lifts.local (h : Lifts I x) (hx : I ≤ maxAt x) {f : MvPolynomial ι ℂ}
    (hf : f ∈ I.radical) : ∃ g, eval x g = 1 ∧ g*f ∈ I := by
  have hm : I.radical ≤ maxAt x := by
    rintro p ⟨n,hn⟩
    have h0 := RingHom.mem_ker.mp (hx hn)
    rw [map_pow] at h0
    exact RingHom.mem_ker.mpr (eq_zero_of_pow_eq_zero h0)
  obtain ⟨D,hD⟩ := h.euler
  obtain ⟨r,hr,hh⟩ := hD.local hm hf
  exact ⟨_,by rw [map_sub,map_one,RingHom.mem_ker.mp hr,sub_zero],hh⟩

theorem reduced {d : MvPolynomial ι ℂ}
    (h : ∀ x, I ≤ maxAt x → eval x d ≠ 0 → Lifts I x) : RadicalOff I d := by
  rw [RadicalOff,Ideal.IsRadical,← IsLocalization.map_radical (Submonoid.powers d)]
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  let J : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {g | g*f ∈ I}
      zero_mem' := by simp
      add_mem' := fun {_ _} ha hb ↦ by
        change (_+_)*f ∈ I
        rw [add_mul]
        exact I.add_mem ha hb
      smul_mem' := fun a _ ha ↦ by
        change (a • _) * f ∈ I
        rw [smul_eq_mul,mul_assoc]
        exact I.mul_mem_left _ ha }
  have hd : d ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    have ht (g) (hg : g ∈ J) : eval z g = 0 := by
      rw [← aeval_eq_eval]
      exact mem_zeroLocus_iff.mp hz g hg
    rw [aeval_eq_eval]
    by_contra he
    have hi : I ≤ maxAt z :=
      fun g hg ↦ RingHom.mem_ker.mpr (ht g (I.mul_mem_right f hg))
    obtain ⟨g,hg,hh⟩ := (h z hi he).local hi hf
    exact one_ne_zero (hg.symm.trans (ht g hh))
  obtain ⟨n,hn⟩ := hd
  exact Ideal.mem_comap.mpr ((IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers d) (Localization.Away d) I f).mpr
      ⟨_,(Submonoid.mem_powers_iff _ _).mpr ⟨n,rfl⟩,hn⟩)

end BMSZ.Analysis.SectionTen.Moment.Jacobian
