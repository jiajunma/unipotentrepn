import CombUnipotent.Theory.CentralKernel

/-! # Extending the invariant character across the Pfaffian coordinate -/

noncomputable section
namespace BMSZ.Theory.Central
open scoped Classical

open BMSZ.Theory.TypeAPacket

variable {R : Type} [Ring R] [Algebra ℂ R]
    {I M : TwoSidedIdeal R} {χ ψ : Character R}

/-- Conjugation induces an algebra homomorphism of the whole center. -/
def onCenter (σ : R ≃ₐ[ℂ] R) : Subalgebra.center ℂ R →ₐ[ℂ] Subalgebra.center ℂ R :=
  (σ.toAlgHom.comp (Subalgebra.center ℂ R).val).codRestrict _ (by
    intro x
    rw [Subalgebra.mem_center_iff]
    intro y
    obtain ⟨y,rfl⟩ := σ.surjective y
    change σ y * σ x.val = σ x.val * σ y
    rw [← map_mul,← map_mul,(Subalgebra.mem_center_iff.mp x.property) y])

theorem onCenter_val (σ : R ≃ₐ[ℂ] R) (x : Subalgebra.center ℂ R) :
    (onCenter σ x).val = σ x.val := rfl

/-- Pull a maximal two-sided ideal back along the automorphism. -/
theorem maximal_pull (u : Duflo R) (χ : Character R) (σ : R ≃ₐ[ℂ] R) (x : R) :
    σ x ∈ maximal u χ ↔ x ∈ maximal u (χ.comp (onCenter σ)) := by
  let K := σ.symm.toRingEquiv.mapTwoSidedIdeal (maximal u χ)
  have he (x : R) : x ∈ K ↔ σ x ∈ maximal u χ := by
    rw [show K = _ from RingEquiv.mapTwoSidedIdeal_apply _ _,TwoSidedIdeal.mem_comap]
    rfl
  have hm : IsCoatom K :=
    (σ.symm.toRingEquiv.mapTwoSidedIdeal.isCoatom_iff _).mpr (maximal_spec u χ).1
  have ho : Over (χ.comp (onCenter σ)) K :=
    fun z hz ↦ (he _).mpr ((maximal_spec u χ).2 (onCenter σ z) hz)
  have hK := (u (χ.comp (onCenter σ))).unique ⟨hm,ho⟩ (maximal_spec u _)
  exact (he x).symm.trans (by rw [hK])

variable {Z : Type}

/-- The invariant coordinates, together with one central element w
whose square is invariant, generate the full center. In the absence
of a Pfaffian one may set w equal to zero and the involution to the identity. -/
structure Extension (R Z : Type) [Ring R] [Algebra ℂ R] where
  inv : Z → Subalgebra.center ℂ R
  w : Subalgebra.center ℂ R
  square : ∃ z, inv z = w * w
  generates : Algebra.adjoin ℂ (insert w (Set.range inv)) = ⊤
  swap : R ≃ₐ[ℂ] R
  fixed : ∀ z, swap (inv z).val = (inv z).val
  negative : swap w.val = -w.val

namespace Extension
variable (F : Extension R Z)

/-- The other possible extension has the opposite Pfaffian eigenvalue. -/
def other (χ : Character R) := χ.comp (onCenter F.swap)

theorem other_inv (χ : Character R) (z : Z) : F.other χ (F.inv z) = χ (F.inv z) :=
  congrArg χ (Subtype.ext (F.fixed z) : onCenter F.swap (F.inv z) = F.inv z)

theorem other_w (χ : Character R) : F.other χ F.w = -χ F.w := by
  change χ (onCenter F.swap F.w) = _
  rw [show onCenter F.swap F.w = -F.w from Subtype.ext F.negative,map_neg]

theorem character_ext (h : ∀ z, χ (F.inv z) = ψ (F.inv z)) (hw : χ F.w = ψ F.w) :
    χ = ψ := by
  ext x
  have hx : x ∈ Algebra.adjoin ℂ (insert F.w (Set.range F.inv)) := by rw [F.generates]; trivial
  refine Algebra.adjoin_induction (motive := fun y _ ↦ χ y = ψ y) ?_ ?_ ?_ ?_ hx
  · rintro y (rfl|⟨z,rfl⟩)
    · exact hw
    · exact h z
  · intro c
    rw [AlgHom.commutes,AlgHom.commutes]
  · intro a b _ _ ha hb
    rw [map_add,map_add,ha,hb]
  · intro a b _ _ ha hb
    rw [map_mul,map_mul,ha,hb]

theorem twice (χ : Character R) : F.other (F.other χ) = χ := by
  apply F.character_ext
  · intro z
    rw [other_inv,other_inv]
  · rw [other_w,other_w,neg_neg]

theorem fixed_iff (χ : Character R) : F.other χ = χ ↔ χ F.w = 0 := by
  constructor
  · intro h
    have h₁ := F.other_w χ
    rw [h] at h₁
    have he : 2 * χ F.w = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h₁
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  · intro h
    exact F.character_ext (F.other_inv χ) (by rw [other_w,h,neg_zero])

end Extension

end BMSZ.Theory.Central
