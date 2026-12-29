import CombUnipotent.Orbit.Eigenflag.FamilyMinor

/-! # Uniqueness of the special plane of a regular frame -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {s : ℂ} {n : ℕ}

open Zariski
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

open Filter
variable {f : ℂ → W →ₗ[ℂ] V}

/-- A regular frame near zero. The columns specialize to a basis
at zero, and their images away from a finite set are prescribed.
Clearing denominators of a rational frame regular at zero gives
the same condition after normalizing its special value. -/
def PlaneLimit (L : ℂ → Submodule ℂ V) (Q : Submodule ℂ V) : Prop :=
  ∃ f : ℂ → Q →ₗ[ℂ] V, polynomial_family f ∧ f 0 = Q.subtype ∧
    ∀ᶠ s in cofinite, range (f s) = L s

/-- Uniqueness follows by taking the combined columns of two
frames. Their rank cannot drop away from zero on a dense open. -/
theorem plane_limit_unique {L : ℂ → Submodule ℂ V} {Q : Submodule ℂ V}
    (hp : PlaneLimit L P) (hq : PlaneLimit L Q) : P = Q := by
  obtain ⟨f,hf,hf₀,hp⟩ := hp
  obtain ⟨g,hg,hg₀,hq⟩ := hq
  have hh : polynomial_family (fun s ↦ (f s).coprod (g s)) := by
    intro x l
    simp only [coprod_apply,map_add]
    exact (functions ℂ).add_mem (hf x.1 l) (hg x.2 l)
  obtain ⟨s,h₁,h₂,h₃⟩ := (hp.and (hq.and (generic_rank hh))).exists
  rw [range_coprod,range_coprod,hf₀,hg₀,Submodule.range_subtype,Submodule.range_subtype,
    h₁,h₂,sup_idem] at h₃
  have hl : P = P ⊔ Q := Submodule.eq_of_le_of_finrank_le le_sup_left
    (h₃.trans (h₁ ▸ finrank_range_le (f s)))
  have hr : Q = P ⊔ Q := Submodule.eq_of_le_of_finrank_le le_sup_right
    (h₃.trans (h₂ ▸ finrank_range_le (g s)))
  exact hl.trans hr.symm

end BMSZ.Orbit.Eigenflag
