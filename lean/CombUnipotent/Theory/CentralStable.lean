import CombUnipotent.Theory.CentralAlternatives

/-! # The greatest proper stable ideal over the invariant character in (2.1) -/

noncomputable section
namespace BMSZ.Theory.Central
open scoped Classical

open BMSZ.Theory.TypeAPacket

variable {R : Type} [Ring R] [Algebra ℂ R]
    {I M : TwoSidedIdeal R} {χ ψ : Character R}
variable {Z : Type}

namespace Extension
variable (F : Extension R Z)

variable {σ : R ≃ₐ[ℂ] R}

/-- Automorphisms induced by the complex group fix all invariant
coordinates and preserve or negate the extra generator. -/
def Allowed (σ : R ≃ₐ[ℂ] R) :=
  (∀ z, σ (F.inv z).val = (F.inv z).val) ∧
  (σ F.w.val = F.w.val ∨ σ F.w.val = -F.w.val)

def core (u : Duflo R) (χ : Character R) : TwoSidedIdeal R :=
  maximal u χ ⊓ maximal u (F.other χ)

theorem singular (u : Duflo R) (h : χ F.w = 0) :
    F.core u χ = maximal u χ := by
  rw [core,(F.fixed_iff χ).mpr h,inf_idem]

theorem distinct (u : Duflo R) (h : χ F.w ≠ 0) :
    maximal u χ ≠ maximal u (F.other χ) :=
  fun he ↦ h ((F.fixed_iff χ).mp (maximal_injective u he.symm))

theorem fixes (u : Duflo R) (χ : Character R)
    (h : ∀ z, σ (F.inv z).val = (F.inv z).val) (hw : σ F.w.val = F.w.val)
    (x : R) : σ x ∈ maximal u χ ↔ x ∈ maximal u χ := by
  have he : χ.comp (onCenter σ) = χ := by
    apply F.character_ext
    · intro z
      exact congrArg χ (Subtype.ext (h z) : onCenter σ (F.inv z) = F.inv z)
    · exact congrArg χ (Subtype.ext hw : onCenter σ F.w = F.w)
  rw [maximal_pull,he]

theorem switches (u : Duflo R) (χ : Character R)
    (h : ∀ z, σ (F.inv z).val = (F.inv z).val) (hw : σ F.w.val = -F.w.val)
    (x : R) : σ x ∈ maximal u χ ↔ x ∈ maximal u (F.other χ) := by
  have he : χ.comp (onCenter σ) = F.other χ := by
    apply F.character_ext
    · intro z
      rw [other_inv]
      exact congrArg χ (Subtype.ext (h z) : onCenter σ (F.inv z) = F.inv z)
    · change χ (onCenter σ F.w) = _
      rw [show onCenter σ F.w = -F.w from Subtype.ext hw,map_neg,other_w]
  rw [maximal_pull,he]

theorem stable (u : Duflo R) (χ : Character R) (h : F.Allowed σ) (x : R) :
    σ x ∈ F.core u χ ↔ x ∈ F.core u χ := by
  rw [core,TwoSidedIdeal.mem_inf,TwoSidedIdeal.mem_inf]
  rcases h with ⟨he,hw|hw⟩
  · rw [F.fixes u _ he hw,F.fixes u _ he hw]
  · rw [F.switches u _ he hw,F.switches u _ he hw,twice,and_comm]

theorem contains (u : Duflo R) (χ : Character R) : F.Equations χ (F.core u χ) := by
  intro z
  refine ⟨relation_mem (maximal_spec u χ).2 _,?_⟩
  exact (F.equations_other _ _).mp (fun _ ↦ relation_mem (maximal_spec u _).2 _) z

theorem proper (u : Duflo R) (χ : Character R) : F.core u χ ≠ ⊤ := by
  intro he
  exact (maximal_spec u χ).1.1 (top_unique (he ▸ (show F.core u χ ≤ maximal u χ from inf_le_left)))

theorem greatest (u : Duflo R) (hI : I ≠ ⊤) (h : F.Equations χ I)
    (hs : ∀ x ∈ I, F.swap x ∈ I) : I ≤ F.core u χ := by
  obtain ⟨M,hm,hM⟩ := extend hI
  rcases (F.all_maximal u χ M).mp ⟨hM,F.equations_mono hm h⟩ with rfl|rfl
  · exact le_inf hm (fun x hx ↦ (F.switches u χ F.fixed F.negative x).mp (hm (hs x hx)))
  · refine le_inf (fun x hx ↦ ?_) hm
    have hw := (F.switches u (F.other χ) F.fixed F.negative x).mp (hm (hs x hx))
    rwa [twice] at hw

end Extension

end BMSZ.Theory.Central
