import CombUnipotent.CountingProof.FrameVolume

/-! # Diagonal lists for an arbitrary reference frame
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

theorem linear_list (A : Triple D) (G : CartanFrame D) (hl : formKind f = .linear) :
    ∃ (a : Basis (Fin r) ℂ V) (x : Fin r → ℤ),
      (∀ i, A.H.val (a i) = (x i : ℂ) • a i) ∧
      ∀ y, Represents A G y ↔ Roots.Conjugate (ambient f) x y := by
  obtain ⟨F, x, hx, _⟩ := triple_cartan A
  have he := represents_iff A (F.compatible_of_no_volume G (by rw [hl]; simp)) hx
  cases F with
  | linear _ a => exact ⟨a, x, by simpa only [CartanFrame.Diagonal, one_mul] using hx, he⟩
  | paired h _ _ => exact (h hl).elim

theorem paired_list (A : Triple D) (G : CartanFrame D) (hl : formKind f ≠ .linear)
    {d : ℕ} (hd : residualDim f = d) {ε : ℂ} (hs : gramSign f = ε) :
    ∃ (a : Basis (Paired r d) ℂ V) (x : Fin r → ℤ),
      (∀ i j, D.B (a i) (a j) = standardGram ε i j) ∧
      (∀ i, A.H.val (a i) = (pairedWeight x i : ℂ) • a i) ∧
      ∀ y, Represents A G y ↔ Roots.Conjugate (ambient f) x y := by
  subst d ε
  by_cases hv : formKind f = .orthogonal ∧ residualDim f = 0
  · obtain ⟨v, h, hg⟩ := G.volume hv.1 hv.2
    obtain ⟨a, x, ha, hx, _⟩ := oriented_triple hv.1 hv.2 v h A
    rw [hv.2, show gramSign f = 1 by simp [gramSign, isOrthogonal, hv.1]]
    exact ⟨a, x, ha.1, hx, oriented_represents A hv.1 hv.2 hg ha hx⟩
  obtain ⟨F, x, hx, _⟩ := triple_cartan A
  have he := represents_iff A (F.compatible_of_no_volume G hv) hx
  cases F with
  | linear h _ => exact (hl h).elim
  | paired _ a ha =>
    exact ⟨a, x, ha, by simpa only [CartanFrame.Diagonal, one_mul] using hx, he⟩

end BMSZ.Counting.DualGroup
