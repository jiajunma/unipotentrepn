import CombUnipotent.AC.PBWImageRing

/-! # The one-level shift between Rees coefficients and filtered sections -/

noncomputable section

namespace BMSZ.AC.Saturation.PBWImage
open Module Counting.Continuation AV Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open scoped Classical

variable {R A : Type} [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A]
  (B : Filtered R) (φ : R →ₐ[ℂ] A)

open Polynomial

/-- The degree zero term of the ring occurs at level one in the
filtration of a module. Level zero itself is zero. -/
def stream (p : FilteredRing B φ) : ℕ → A
  | 0 => 0
  | n+1 => p.val.coeff n

def sections : FilteredRing B φ →ₗ[ℂ] (Image.levels B φ).sections where
  toFun p := ⟨stream B φ p, by
    refine ⟨?_,p.val.natDegree + 2,?_⟩
    · rintro (_|n)
      · exact Submodule.zero_mem _
      rw [levels]
      exact p.prop n
    rintro (_|n) hn
    · omega
    exact coeff_eq_zero_of_natDegree_lt (by omega)⟩
  map_add' p q := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact (zero_add _).symm
    | succ n => exact coeff_add p.val q.val n
  map_smul' c p := by
    apply Subtype.ext
    funext n
    cases n with
    | zero => exact (smul_zero c).symm
    | succ n => exact Polynomial.coeff_smul c p.val n

theorem at_degree (p : FilteredRing B φ) (n : ℕ) :
    (sections B φ p).val (n+1) = p.val.coeff n := rfl

def sectionClass : FilteredRing B φ →ₗ[ℂ] (Image.levels B φ).Gr :=
  (Image.levels B φ).lower.mkQ.comp (sections B φ)

theorem lower_iff (p : FilteredRing B φ) :
    sections B φ p ∈ (Image.levels B φ).lower ↔ reduce B φ p = 0 := by
  rw [reduce,Rees.quotient_coeff]
  change (∀ n, p.val.coeff n ∈ (Image.levels B φ).space n) ↔ _
  constructor
  · intro hp
    refine ⟨?_,fun n ↦ ?_⟩
    · simpa only [Layers.start,Submodule.mem_bot] using hp 0
    rw [← levels]
    exact hp (n+1)
  rintro ⟨h0,hp⟩ (_|n)
  · rw [h0]
    exact Submodule.zero_mem _
  rw [levels]
  exact hp n

theorem section_zero (p : FilteredRing B φ) :
    sectionClass B φ p = 0 ↔ reduce B φ p = 0 :=
  (Submodule.Quotient.mk_eq_zero _).trans (lower_iff B φ p)

end BMSZ.AC.Saturation.PBWImage
