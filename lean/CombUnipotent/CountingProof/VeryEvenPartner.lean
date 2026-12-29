import CombUnipotent.CountingProof.CartanVeryEven
import CombUnipotent.CountingProof.TripleChange

/-! # A second very even triple in a fixed orientation
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Model n f V} {e : V ≃ₗ[ℂ] V}

theorem exchange_diagonal (h : Coordinates D D e) (X : lie D) (a : Basis (Paired n 0) ℂ V) (x : Fin n → ℤ) (k : Fin n) (he : ∀ i, e (a i) = a (flipPair k i)) (hx : ∀ i, X.val (a i) = (pairedWeight x i : ℂ) • a i) :
  ∀ i, (changeLie h X).val (a i) = (pairedWeight (flipWeight k x) i : ℂ) • a i := by
  intro i
  have hinv : flipPair k (flipPair k i) = i := by
    unfold flipPair
    exact Equiv.swap_apply_self _ _ _
  have hE : e (a (flipPair k i)) = a i := by
    rw [he (flipPair k i), hinv]
  have hchange := changeLie_apply h X (a (flipPair k i))
  rw [hE] at hchange
  rw [hchange, hx (flipPair k i), map_smul, hE, flip_pair_weight]

/-- Exchange one hyperbolic pair in the original space. The resulting
triple has the same Jordan rows and a different half-neutral orbit. -/
theorem very_even_partner {xs : DualPart} (A : Triple D) (hr : Rows A.E xs)
    (he : ∀ d ∈ xs, d % 2 = 0) (ho : formKind f = .orthogonal)
    (hd : residualDim f = 0) {v : Fin (2*n) → V} (hv : UnitVolume D v)
    (k : Fin n) :
    ∃ A' : Triple D, Rows A'.E xs ∧
      ¬Conjugate ((2 : ℂ)⁻¹ • A.H) ((2 : ℂ)⁻¹ • A'.H) := by
  obtain ⟨a, x, ha, hx, _⟩ := oriented_neutral_frame ho hd v hv A hr
  let u := a.equiv a (flipPair k)
  have hu (i) : u (a i) = a (flipPair k i) := by simp [u]
  have hc : Coordinates D D u := by
    have h : D.B.comp u.toLinearMap u.toLinearMap = D.B := by
      apply a.ext
      intro i
      apply a.ext
      intro j
      change D.B (u (a i)) (u (a j)) = D.B (a i) (a j)
      rw [hu, hu, ha.1, ha.1, flip_gram]
    exact fun p q ↦ LinearMap.congr_fun (LinearMap.congr_fun h p) q
  exact ⟨A.change hc, rows_change hc hr, very_even_separate A (A.change hc) hr he ho hd
    ha ha x k hx (exchange_diagonal hc A.H a x k hu hx)⟩

end BMSZ.Counting.DualGroup
