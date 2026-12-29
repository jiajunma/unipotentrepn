import CombUnipotent.Symmetric.MarkedMatchDelta
import CombUnipotent.Symmetric.MarkedRootCorrection
import CombUnipotent.Symmetric.MarkedTorusDifferential

/-! # Changing the compact designation only on the positive imaginary roots -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan
attribute [local instance 100] LieRing.ofAssociativeRing

theorem restrict_imaginary {n : ℕ} {x : Marked n} {u : Bool} (a : Equiv.Perm (Fin n))
    (C D : Fin n → Fin n → Prop) (h : ∀ i j, x.imaginary u i j → (D i j ↔ C i j)) :
    x.SameCompact u a 1 C D := by
  intro i j hp
  simpa using h i j hp.1

theorem delta2_positive_congr {n : ℕ} {x : Marked n} {u : Bool} (a : Equiv.Perm (Fin n))
    (C D : Fin n → Fin n → Prop) (h : x.SameCompact u a 1 C D) :
    x.delta2 u a D = x.delta2 u a C := by
  funext i
  have hp : x.Matches x 1 := fun _ ↦ rfl
  simpa using hp.delta2 (mul_one a) h i

theorem actual_of_delta2 {n : ℕ} {x : Marked n} {u : Bool} (a : Equiv.Perm (Fin n))
    (C D : Fin n → Fin n → Prop) (hd : x.delta2 u a D = x.delta2 u a C) (w ν : Fin n → ℤ) :
    x.actualWeight u D w a ν = x.actualWeight u C w a ν := by
  funext i
  rw [x.actual_apply u D w a ν i, x.actual_apply u C w a ν i, hd]

theorem correction_of_delta2 {n : ℕ} {x : Marked n} {u : Bool} {V : Type*} [AddCommGroup V]
    [Module ℂ V] (B : Basis (Fin n) ℂ V) {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →* V ≃ₗ[ℂ] V} {φ : G →* ℂ} {K : Subgroup G} (h : CircleCoordinates ρ φ K B x u)
    (a : Equiv.Perm (Fin n)) (P : Dual ℂ (diagonalLie B) → Prop) (C : Fin n → Fin n → Prop)
    (he : x.delta2 u a (compactPairs B P) = x.delta2 u a C) :
    rootCorrection B a (complexTangent ρ φ K) P = weight B (fun i ↦ (x.delta2 u a C i : ℂ) / 2) := by
  rw [h.correction_eq a P, he]

theorem shift_of_actual {n : ℕ} {x : Marked n} {u : Bool} {V : Type*} [AddCommGroup V]
    [Module ℂ V] (B : Basis (Fin n) ℂ V) {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →* V ≃ₗ[ℂ] V} {φ : G →* ℂ} {K : Subgroup G} (h : CircleCoordinates ρ φ K B x u)
    (a : Equiv.Perm (Fin n)) (P : Dual ℂ (diagonalLie B) → Prop) (C : Fin n → Fin n → Prop)
    (w ν : Fin n → ℤ) (he : x.actualWeight u (compactPairs B P) w a ν = x.actualWeight u C w a ν) :
    xiDual B a (abstractWeight (fun i ↦ (w i : ℂ) / 2 + (ν i : ℂ))) + rootCorrection B a (complexTangent ρ φ K) P = weight B (fun i ↦ (x.actualWeight u C w a ν i : ℂ) / 2) := by
  rw [Cartan.CircleCoordinates.shiftedWeight_eq h a P w ν, he]

theorem pullback_differential_iff {n : ℕ} {x : Marked n} {u : Bool} {V : Type*} [AddCommGroup V]
    [Module ℂ V] (B : Basis (Fin n) ℂ V) {G : Type*} [Group G] (e : x.torus u ≃* G) (χ : G →* ℂ)
    (k : Fin n → ℤ) (d : Dual ℂ (diagonalLie B)) (hd : d = weight B (fun i ↦ (k i : ℂ) / 2)) :
    HasCartanDifferential B (fun v : x.motions u ↦ e (ray v)) χ d ↔ HasWeight (χ.comp e.toMonoidHom) k := by
  rw [hd]
  exact differential_weight_iff B (χ.comp e.toMonoidHom) k

end BMSZ.Counting.Symmetric.Marked.Cartan
