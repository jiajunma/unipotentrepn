import CombUnipotent.LeviExtension.LiftGrading

/-! # Covariance and compact projections on the enlarged lattice -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y Z K : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
  [IsScalarTower ℂ Plane Y] [Group K] (ρ : K →* End Plane Y)

def translates (x : Y) : Submodule ℂ Y := Submodule.span ℂ (Set.range fun k ↦ ρ k x)

def Stable (P : Submodule Plane Y) : Prop := ∀ k x, x ∈ P → ρ k x ∈ P

variable {ρ} {A : Submodule Plane Y} {D : Z → End Plane Y} {T : Finset Y}

omit [Module ℂ Y] [IsScalarTower ℂ Plane Y] in
theorem stable_enlarge (h : Stable ρ A)
    (hd : ∀ k z, ∃ w, ∀ y, ρ k (D z y) = D w (ρ k y))
    (ht : ∀ k x, x ∈ T → ρ k x ∈ enlarge A D T) :
    Stable ρ (enlarge A D T) := by
  intro k
  let P := (enlarge A D T).comap (ρ k)
  have ha : A ≤ P := fun x hx ↦ original_le (h k x hx)
  have hb : (T : Set Y) ⊆ P := fun x hx ↦ ht k x hx
  have hp : Preserves D P := by
    intro z x hx
    obtain ⟨w,e⟩ := hd k z
    change ρ k (D z x) ∈ enlarge A D T
    rw [e]
    exact enlarged_stable w _ hx
  exact fun _ hx ↦ enlarge_le ha hb hp hx

theorem projection_stable (h : Stable ρ A) (P : Y → Y)
    (hp : ∀ y, P y ∈ translates ρ y) : ∀ x ∈ A, P x ∈ A := by
  intro x hx
  have hs : translates ρ x ≤ A.restrictScalars ℂ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact h k x hx
  exact hs (hp x)

end BMSZ.Theory.LeviExtension.CompactLift
