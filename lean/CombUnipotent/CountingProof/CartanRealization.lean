import CombUnipotent.CountingProof.CartanPermutation
import CombUnipotent.CountingProof.CartanExchange

/-! # Realization of signed permutations in a paired frame
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open SignedPerm Roots
open scoped Classical

variable {n d : ℕ} {ε : ℂ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem signed_basis (he : ε * ε = 1) (B : LinearMap.BilinForm ℂ V)
    (H : Module.End ℂ V) (b : Basis (Paired n d) ℂ V) (y : Fin n → ℤ)
    (hg : ∀ i j, B (b i) (b j) = standardGram ε i j)
    (hb : ∀ i, H (b i) = (pairedWeight y i : ℂ) • b i)
    (g : SignedPerm (Fin n)) (x : Fin n → ℤ) (hx : Sends g x y) :
    ∃ c : Basis (Paired n d) ℂ V,
      (∀ i j, B (c i) (c j) = standardGram ε i j) ∧
      (∀ i, H (c i) = (pairedWeight x i : ℂ) • c i) ∧
      (ε = 1 → b.det c = parity g) := by
  revert x
  induction g using signed_induction with
  | perm p =>
    intro x hx
    refine ⟨b.reindex (permutePairs p).symm, ?_, ?_, ?_⟩
    · intro i j
      simp only [Basis.reindex_apply, Equiv.symm_symm, hg, permutePairs_gram]
    · intro i
      simp only [Basis.reindex_apply, Equiv.symm_symm, hb, permutePairs_weight p hx]
    · intro _
      rw [permutePairs_det, parity_permute]
  | step g k ih =>
    intro x hx
    have h : Sends g (flipWeight k x) y := by
      intro i
      have hi := hx i
      change (y (g.π i) : ℂ) = g.ε i * (if i = k then -1 else 1) * x i at hi
      by_cases e : i = k
      · simpa [flipWeight, e] using hi
      · simpa [flipWeight, e] using hi
    obtain ⟨a, ha, hw, hd⟩ := ih _ h
    obtain ⟨c, hc, hv, ht⟩ := exchange_pair k he B H b a x ha hw
    refine ⟨c, hc, hv, fun hε ↦ ?_⟩
    rw [ht hε, hd hε, map_mul, parity_flip, mul_neg_one]

theorem paired_isometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℂ V) (X Y : Module.End ℂ V)
    (a b : Basis ι ℂ V) (z : ι → ℤ) (hg : ∀ i j, B (a i) (a j) = B (b i) (b j))
    (ha : ∀ i, X (a i) = (z i : ℂ) • a i)
    (hb : ∀ i, Y (b i) = (z i : ℂ) • b i) :
    ∃ e : V ≃ₗ[ℂ] V, (∀ u v, B (e u) (e v) = B u v) ∧
      (∀ v, Y (e v) = e (X v)) ∧ LinearMap.det e.toLinearMap = a.det b := by
  let e := a.equiv b (Equiv.refl _)
  have h (i) : e (a i) = b i := by simp [e]
  have he : B.comp e.toLinearMap e.toLinearMap = B := by
    apply a.ext
    intro i
    apply a.ext
    intro j
    change B (e (a i)) (e (a j)) = _
    rw [h, h, hg]
  have hw : Y.comp e.toLinearMap = e.toLinearMap.comp X := by
    apply a.ext
    intro i
    change Y (e (a i)) = e (X (a i))
    rw [ha, map_smul, h, hb]
  refine ⟨e, fun u v ↦ LinearMap.congr_fun (LinearMap.congr_fun he u) v,
    fun v ↦ LinearMap.congr_fun hw v, ?_⟩
  have hv : e.toLinearMap ∘ a = ⇑b := funext h
  rw [← hv, a.det_comp, a.det_self, mul_one]

end BMSZ.Counting.DualGroup
