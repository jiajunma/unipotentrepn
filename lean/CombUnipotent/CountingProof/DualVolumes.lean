import CombUnipotent.CountingProof.DualOrientation
import CombUnipotent.CountingProof.DualRows

/-! # Top wedges and the half-neutral representative for every triple

The zero triple supplies a normalized orientation on each even
orthogonal model. A subsequent triple can be put into a frame
for any prescribed normalized volume on the same space.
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

theorem triple_cartan (A : Triple D) :
    ∃ (F : CartanFrame D) (z : Fin n → ℤ),
      F.Diagonal A.H.val 1 z ∧ F.Diagonal ((2 : ℂ)⁻¹ • A.H.val) (2 : ℂ)⁻¹ z := by
  obtain ⟨_, hr, _⟩ := triple_has_rows A
  exact neutral_frame A hr

theorem paired_unitVolume (D : Model n f V) (ho : formKind f = .orthogonal)
    (a : Basis (Paired n 0) ℂ V) (ha : ∀ i j, D.B (a i) (a j) = standardGram 1 i j) :
    UnitVolume D (a.reindex (orderedPairs n)) := by
  obtain ⟨C, hC⟩ := classical_realization D (by rw [ho]; decide)
  have ht := ordered_top C a (by rw [hC.form]; exact ha)
  unfold gram at ht
  rw [hC.form] at ht
  exact ht

theorem unitVolume_exists (D : Model n f V) (ho : formKind f = .orthogonal)
    (hd : residualDim f = 0) :
    ∃ a : Basis (Fin (2*n)) ℂ V, UnitVolume D a := by
  obtain ⟨F, _, _⟩ := triple_cartan (trivial D)
  have p : ∃ b : Basis (Paired n (residualDim f)) ℂ V,
      ∀ i j, D.B (b i) (b j) = standardGram (gramSign f) i j := by
    cases F with
    | linear h _ => rw [ho] at h; contradiction
    | paired _ b hb => exact ⟨b, hb⟩
  rw [hd, show gramSign f = 1 by simp [gramSign, isOrthogonal, ho]] at p
  obtain ⟨b, hb⟩ := p
  exact ⟨_, paired_unitVolume D ho b hb⟩

theorem oriented_triple (ho : formKind f = .orthogonal) (hd : residualDim f = 0)
    (v : Fin (2*n) → V) (hv : UnitVolume D v) (A : Triple D) :
    ∃ (c : Basis (Paired n 0) ℂ V) (z : Fin n → ℤ), OrientedBasis D v c ∧
      (∀ i, A.H.val (c i) = (pairedWeight z i : ℂ) • c i) ∧
      ∀ i, ((2 : ℂ)⁻¹ • A.H.val) (c i) =
        ((2 : ℂ)⁻¹ * (pairedWeight z i : ℂ)) • c i := by
  obtain ⟨_, hr, _⟩ := triple_has_rows A
  exact oriented_neutral_frame ho hd v hv A hr

theorem opposite_unitVolume (ho : formKind f = .orthogonal) (hd : residualDim f = 0)
    (k : Fin n)
    {v : Fin (2*n) → V} (hv : UnitVolume D v) :
    ∃ a b : Basis (Fin (2*n)) ℂ V, UnitVolume D a ∧ UnitVolume D b ∧
      (∀ F : V [⋀^Fin (2*n)]→ₗ[ℂ] ℂ, F a = F v) ∧ a.det b = -1 := by
  obtain ⟨a, _, ha, _⟩ := oriented_triple ho hd v hv (trivial D)
  let b := a.reindex (flipPair k).symm
  have hb (i j) : D.B (b i) (b j) = standardGram 1 i j := by
    simp only [b, Basis.reindex_apply, Equiv.symm_symm, ha.1, flip_gram]
  exact ⟨_, _, paired_unitVolume D ho a ha.1, paired_unitVolume D ho b hb,
    ha.2, ordered_both_signs a k⟩

end BMSZ.Counting.DualGroup
