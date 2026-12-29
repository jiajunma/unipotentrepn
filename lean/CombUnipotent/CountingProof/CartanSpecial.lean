import CombUnipotent.CountingProof.CartanDeterminant
import CombUnipotent.CountingProof.CartanMatch
import CombUnipotent.CountingProof.CartanIntertwiner
import CombUnipotent.CountingProof.DualCartanFrame

/-! # The special group criterion in a pair of compatible frames
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots SignedPerm
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {D : Model n f V} {X Y : lie D}

open BMSZ.Orbit

/-- A zero weight lets us choose either parity without changing the list. -/
theorem even_of_zero {x y : Fin n → ℤ} (g : SignedPerm (Fin n))
    (hg : Sends g x y) (k : Fin n) (hk : x k = 0) :
    ∃ u : SignedPerm (Fin n), parity u = 1 ∧ Sends u x y := by
  rcases mul_self_eq_one_iff.mp (parity_sq g) with h|h
  · exact ⟨g, h, hg⟩
  have ht : Sends (SignedPerm.flip k) x x := by
    intro i
    by_cases e : i = k <;> simp [SignedPerm.flip, e, hk]
  exact ⟨g * SignedPerm.flip k, by rw [map_mul, parity_flip, h, neg_mul_neg, one_mul],
    hg.mul ht⟩

theorem ambient_parity (hl : formKind f ≠ .linear) (g : SignedPerm (Fin n)) :
    g ∈ weyl (Fin n) (ambient f) ↔
      (formKind f = .orthogonal → residualDim f = 0 → parity g = 1) := by
  cases f with
  | classical s => cases s <;> simp [ambient, formKind, residualDim, weyl, mem_even]
  | _ => exact (hl rfl).elim

theorem paired_conjugate_iff {d : ℕ} {C : ClassicalSpace V}
    (hC : ClassicalMatch D C) (hd : residualDim f = d)
    (a b : Basis (Paired n d) ℂ V) (x y : Fin n → ℤ)
    (ha : ∀ i j, C.B (a i) (a j) = standardGram C.ε i j)
    (hb : ∀ i j, C.B (b i) (b j) = standardGram C.ε i j)
    (hx : ∀ i, X.val (a i) = (pairedWeight x i : ℂ) • a i)
    (hy : ∀ i, Y.val (b i) = (pairedWeight y i : ℂ) • b i)
    (hor : C.ε = 1 → d = 0 → a.det b = 1) :
    Conjugate X Y ↔ Roots.Conjugate (ambient f) x y := by
  have hw (g : SignedPerm (Fin n)) :
      g ∈ weyl (Fin n) (ambient f) ↔ (C.ε = 1 → d = 0 → parity g = 1) := by
    rw [ambient_parity hC.nonlinear, hC.orthogonal_iff, hd]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := match_paired (h.multiplicities a b _ _ hx hy)
    by_cases hn : ∀ i, x i ≠ 0
    · refine ⟨g, (hw g).mpr ?_, hg⟩
      intro hε hzero
      subst hzero
      obtain ⟨e, he, hi, ht⟩ := signed_intertwiner (C := C) a b x y ha hb hx hy g hg
      have heq := det_of_special_diagonal ((classical_conjugate_iff hC).mp h) hε
        a x hn (by simpa only [hε] using ha) hx e he hi
      rwa [ht hε, hor hε rfl, one_mul] at heq
    · obtain ⟨k, hk⟩ := not_forall.mp hn
      have hk : x k = 0 := not_ne_iff.mp hk
      obtain ⟨u, hu, ht⟩ := even_of_zero g hg k hk
      exact ⟨u, (hw u).mpr (fun _ _ ↦ hu), ht⟩
  · rintro ⟨g, h, hg⟩
    apply (classical_conjugate_iff hC).mpr
    obtain ⟨e, he, hi, ht⟩ := signed_intertwiner (C := C) a b x y ha hb hx hy g hg
    by_cases hzero : d = 0
    · refine ⟨e, he, ?_, hi⟩
      intro hε
      rw [ht hε, hor hε hzero, (hw g).mp h hε hzero, mul_one]
    · have hodd : Odd (finrank ℂ V) := by
        obtain ⟨hsize, hle, _⟩ := paired_dim (n := n) hC.nonlinear
        rw [D.size, hsize]
        exact ⟨n, by omega⟩
      exact special_odd hodd e he hi

end BMSZ.Counting.DualGroup
