import CombUnipotent.CountingProof.CartanElement

/-! # Orientations of the half-diagonal representatives
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r m n : ℕ} {f g : Family} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Model r f V}

/-- In even orthogonal dimension, all coordinate operators of the frame
are diagonal in a standard basis giving this top wedge. -/
def CartanFrame.Oriented (G : CartanFrame D) (v : Fin (2*r) → V) : Prop :=
  ∃ a : Basis (Paired r 0) ℂ V, OrientedBasis D v a ∧
    ∀ (z : Fin r → ℤ) i, (G.element z).val (a i) = (pairedWeight z i : ℂ) • a i

theorem CartanFrame.volume (G : CartanFrame D) (ho : formKind f = .orthogonal)
    (hd : residualDim f = 0) :
    ∃ a : Basis (Fin (2*r)) ℂ V, UnitVolume D a ∧ G.Oriented a := by
  have hp : ∃ a : Basis (Paired r (residualDim f)) ℂ V,
      (∀ i j, D.B (a i) (a j) = standardGram (gramSign f) i j) ∧
      ∀ (z : Fin r → ℤ) i, (G.element z).val (a i) = (pairedWeight z i : ℂ) • a i := by
    cases G with
    | linear h _ => rw [ho] at h; contradiction
    | paired hn a ha =>
      refine ⟨a, ha, fun z ↦ ?_⟩
      simpa only [CartanFrame.Diagonal, one_mul] using
        (CartanFrame.paired hn a ha).diagonal_element z
  rw [hd, show gramSign f = 1 by simp [gramSign, isOrthogonal, ho]] at hp
  obtain ⟨a, ha, he⟩ := hp
  exact ⟨_, paired_unitVolume D ho a ha, a, ⟨ha, fun _ ↦ rfl⟩, he⟩

theorem oriented_represents (A : Triple D) {G : CartanFrame D} (ho : formKind f = .orthogonal)
    (hd : residualDim f = 0) {v : Fin (2*r) → V} (hg : G.Oriented v)
    {a : Basis (Paired r 0) ℂ V} (ha : OrientedBasis D v a) {x : Fin r → ℤ}
    (hx : ∀ i, A.H.val (a i) = (pairedWeight x i : ℂ) • a i) (y : Fin r → ℤ) :
    Represents A G y ↔ Roots.Conjugate (ambient f) x y := by
  obtain ⟨b, hb, hy⟩ := hg
  rw [Represents, conjugate_smul_iff (by norm_num : (2 : ℂ)⁻¹ ≠ 0)]
  exact oriented_conjugate_iff (X := A.H) (Y := G.element y) ho hd ha hb x y hx (hy y)

/-- In the remaining cases the determinant condition is vacuous. -/
theorem CartanFrame.compatible_of_no_volume (F G : CartanFrame D)
    (h : ¬ (formKind f = .orthogonal ∧ residualDim f = 0)) : F.Compatible G := by
  cases F <;> cases G <;> first | trivial | exact fun ho hd ↦ (h ⟨ho,hd⟩).elim

end BMSZ.Counting.DualGroup
