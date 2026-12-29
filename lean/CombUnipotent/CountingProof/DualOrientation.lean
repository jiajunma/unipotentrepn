import CombUnipotent.CountingProof.CartanOrient
import CombUnipotent.CountingProof.DualCartanFrame

/-! # Oriented Cartan frames for the orthogonal dual in even dimension

The prescribed volume is represented by any ordered list with
normalized top pairing one. The resulting diagonal basis has
the same values under all top alternating forms.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V}

open BMSZ.Orbit.Orientation

/-- Condition (6.4) with the flag-compatible top pairing of C04. -/
def UnitVolume (D : Model n f V) (v : Fin (2*n) → V) : Prop :=
  top (Matrix.of fun i j ↦ D.B (v i) (v j)) = 1

/-- A paired basis with the specified Gram matrix and top wedge. -/
def OrientedBasis (D : Model n f V) (v : Fin (2*n) → V) (b : Basis (Paired n 0) ℂ V) :
    Prop :=
  (∀ i j, D.B (b i) (b j) = standardGram 1 i j) ∧
  ∀ F : V [⋀^Fin (2*n)]→ₗ[ℂ] ℂ, F (b.reindex (orderedPairs n)) = F v

theorem oriented_frame_exists {ι : Type*} [Fintype ι] (ho : formKind f = .orthogonal)
    (hd : residualDim f = 0) (v : Fin (2*n) → V) (hv : UnitVolume D v) (H : lie D)
    (b : Basis ι ℂ V) (w : ι → ℤ) (hb : ∀ i, H.val (b i) = (w i : ℂ) • b i) :
    ∃ (c : Basis (Paired n 0) ℂ V) (z : Fin n → ℤ), OrientedBasis D v c ∧
      ∀ i, H.val (c i) = (pairedWeight z i : ℂ) • c i := by
  have hl : formKind f ≠ .linear := by rw [ho]; decide
  obtain ⟨C, hC⟩ := classical_realization D hl
  have hu : top (gram C v) = 1 := by
    unfold gram
    rw [hC.form]
    exact hv
  obtain ⟨F, z, hz⟩ := cartan_frame_exists H b w hb
  cases F with
  | linear h _ => exact (hl h).elim
  | paired _ a ha =>
    simp only [CartanFrame.Diagonal, one_mul] at hz
    have he : gramSign f = 1 := by simp [gramSign, isOrthogonal, ho]
    rw [he] at ha
    generalize heq : residualDim f = d at a ha hz
    have : d = 0 := heq.symm.trans hd
    clear heq
    subst d
    obtain ⟨u, hu'⟩ := basis_of_unit (a.reindex (orderedPairs n)) hu
    have hau : top (gram C u) = 1 := by rwa [hu']
    have hh (i j) : C.B (a i) (a j) = standardGram 1 i j := by rw [hC.form, ha]
    obtain ⟨c, y, hy, hg, hvol, _⟩ := orient_diagonal C H.val u hau a z hz hh
    rw [hC.form] at hg
    exact ⟨c, y, ⟨hg, fun G ↦ (hvol G).trans (congrArg G hu')⟩, hy⟩

theorem oriented_neutral_frame (ho : formKind f = .orthogonal)
    (hd : residualDim f = 0) (v : Fin (2*n) → V) (hv : UnitVolume D v)
    (A : Triple D) {xs : DualPart} (h : Rows A.E xs) :
    ∃ (c : Basis (Paired n 0) ℂ V) (z : Fin n → ℤ), OrientedBasis D v c ∧
      (∀ i, A.H.val (c i) = (pairedWeight z i : ℂ) • c i) ∧
      ∀ i, ((2 : ℂ)⁻¹ • A.H.val) (c i) =
        ((2 : ℂ)⁻¹ * (pairedWeight z i : ℂ)) • c i := by
  obtain ⟨b, hb⟩ := rows_basis A h
  obtain ⟨c, z, hc, he⟩ := oriented_frame_exists ho hd v hv A.H b Diagonal.stringWeight hb
  refine ⟨c, z, hc, he, fun i ↦ ?_⟩
  rw [LinearMap.smul_apply, he, smul_smul]

end BMSZ.Counting.DualGroup
