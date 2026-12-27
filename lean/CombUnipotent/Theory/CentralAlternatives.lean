import CombUnipotent.Theory.CentralExtension

/-! # Classify the maximal ideals over an invariant central character by its two lifts -/

noncomputable section
namespace BMSZ.Theory.Central
open scoped Classical

open BMSZ.Theory.TypeAPacket

variable {R : Type} [Ring R] [Algebra ℂ R]
    {I M : TwoSidedIdeal R} {χ ψ : Character R}
variable {Z : Type}

namespace Extension
variable (F : Extension R Z)

/-- Equations of the invariant character, evaluated without a choice
of sign for the extra central generator. -/
def Equations (χ : Character R) (I : TwoSidedIdeal R) :=
  ∀ z, relation χ (F.inv z) ∈ I

theorem equations_mono (h : I ≤ M) (hk : F.Equations χ I) :
    F.Equations χ M := fun z ↦ h (hk z)

theorem equations_other (χ : Character R) (I : TwoSidedIdeal R) :
    F.Equations (F.other χ) I ↔ F.Equations χ I := by
  simp only [Equations,relation,other_inv]

theorem over (h : F.Equations χ I) (hw : relation χ F.w ∈ I) : Over χ I := by
  apply over_of_generators F.generates
  rintro _ (rfl|⟨z,rfl⟩)
  · exact hw
  · exact h z

theorem central_relation (χ : Character R) (x : Subalgebra.center ℂ R) (r : R) :
    r * relation χ x = relation χ x * r := by
  rw [relation,mul_sub,sub_mul,Subalgebra.mem_center_iff.mp x.property,
    (Algebra.commutes (χ x) r)]

theorem product (h : F.Equations χ I) :
    relation (F.other χ) F.w * relation χ F.w ∈ I := by
  obtain ⟨z,hz⟩ := F.square
  have hs := h z
  rw [hz,relation,map_mul,Subalgebra.coe_mul,map_mul] at hs
  simp only [relation,other_w,map_neg,sub_neg_eq_add]
  rw [add_mul,mul_sub,mul_sub,(Algebra.commutes (χ F.w) F.w.val)]
  rwa [sub_add_sub_cancel]

theorem alternatives (hM : IsCoatom M) (h : F.Equations χ M) :
    Over χ M ∨ Over (F.other χ) M := by
  rcases factor hM (central_relation χ F.w) (F.product h) with ha|hb
  · exact Or.inl (F.over h ha)
  · exact Or.inr (F.over ((F.equations_other _ _).mpr h) hb)

/-- The maximal ideals over the invariant character. -/
theorem all_maximal (u : Duflo R) (χ : Character R) (M : TwoSidedIdeal R) :
    IsCoatom M ∧ F.Equations χ M ↔
    M = maximal u χ ∨ M = maximal u (F.other χ) := by
  constructor
  · rintro ⟨hm,he⟩
    apply (F.alternatives hm he).imp
    · exact fun h ↦ (u _).unique ⟨hm,h⟩ (maximal_spec u _)
    · exact fun h ↦ (u _).unique ⟨hm,h⟩ (maximal_spec u _)
  · rintro (rfl|rfl)
    · exact ⟨(maximal_spec u χ).1,fun _ ↦ relation_mem (maximal_spec u χ).2 _⟩
    · exact ⟨(maximal_spec u _).1,(F.equations_other _ _).mp
        fun _ ↦ relation_mem (maximal_spec u _).2 _⟩

end Extension

end BMSZ.Theory.Central
