import CombUnipotent.LeviExtension.SymbolCoordinates
import CombUnipotent.LeviExtension.SymbolLifts

/-! # Homogeneous compact lifts from the semisimple fibre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y Z : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
  [IsScalarTower ℂ Plane Y] [AddCommGroup Z] [Module ℂ Z] (D : Z →ₗ[ℂ] End Plane Y)


variable {K : Type} [Group K] {ρ : K →* End Plane Y} {F : ℕ → End ℂ Y}

omit [Module ℂ Y] [IsScalarTower ℂ Plane Y] in
theorem stable_bot (ρ : K →* End Plane Y) : Stable ρ ⊥ := by
  intro g y hy
  simp only [Submodule.mem_bot] at hy ⊢
  rw [hy,map_zero]

omit [IsScalarTower ℂ Plane Y] in
theorem graded_bot (F : ℕ → End ℂ Y) : Graded F (⊥ : Submodule Plane Y) := by
  intro y hy n
  simp only [Submodule.mem_bot] at hy ⊢
  rw [hy,map_zero]

theorem compact_point_lifts (hw : Submodule.span ℂ (homogeneous F) = ⊤)
    (hfin : ∀ x, Module.Finite ℂ (translates ρ x))
    (hk : ∀ k n x, F n (ρ k x) = ρ k (F n x))
    (hcov : ∀ k z, ∃ w, ∀ y, ρ k (D z y) = D w (ρ k y))
    (hp : ∀ i : Fin 2, Raises F (fun y ↦ (MvPolynomial.X i : Plane) • y))
    (hd : ∀ a, Raises F (D a))
    (h : Module.Finite (part D) (symbolPoint D)) :
    ∃ S : Finset Y, (S : Set Y) ⊆ homogeneous F ∧
      Stable ρ (enlarge ⊥ D S) ∧ Graded F (enlarge ⊥ D S) ∧
      ∀ x, ∃ y ∈ enlarge ⊥ D S, (relations D).mkQ y = (relations D).mkQ x := by
  obtain ⟨T,ht,he⟩ := finite_point_lifts D _ hw h
  obtain ⟨S,hS,hs,hu⟩ := compact_lifts hfin hk T ht
  refine ⟨S,hs,compact_enlargement (stable_bot ρ) hcov hu,
    graded_enlarge hp hd (graded_bot F) hs,?_⟩
  intro x
  obtain ⟨y,hy,hey⟩ := he x
  exact ⟨y,enlarge_le (D := ⇑D) (T := T) bot_le
    (fun _ h ↦ lifts_mem (hS h)) enlarged_stable hy,hey⟩

end BMSZ.Theory.LeviExtension.CompactLift
