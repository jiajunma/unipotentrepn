import CombUnipotent.CountingProof.CartanOpposite
import CombUnipotent.CountingProof.CartanMultiplicity
import CombUnipotent.CountingProof.CartanPairs

/-! # The paired coordinate list of a diagonalizable skew operator

Count both eigenspaces using the given eigenbasis. The perfect
pairing matches their dimensions, so the list can be put into
opposite pairs with at most one residual zero.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open LinearMap
open scoped Classical

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Fintype ι]
  {B : LinearMap.BilinForm ℂ V} {H : Module.End ℂ V}

theorem opposite_dimension (hs : B.IsSkewAdjoint H) (hn : B.Nondegenerate)
    (b : Basis ι ℂ V) (w : ι → ℤ) (hb : ∀ i, H (b i) = (w i : ℂ) • b i) (a : ℂ) :
    finrank ℂ (H.eigenspace a) = finrank ℂ (H.eigenspace (-a)) := by
  let U := H.eigenspace a
  let W := H.eigenspace (-a)
  have hp := opposite_perfect B H hs hn b (fun i ↦ w i) hb a
  let D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ := LinearMap.domRestrict₁₂ B U W
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    apply hp.1 x.val (Module.End.mem_eigenspace_iff.mp x.prop)
    intro y hy
    exact LinearMap.congr_fun hx (⟨y, Module.End.mem_eigenspace_iff.mpr hy⟩ : W)
  have hj : Function.Injective D.flip := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    apply Subtype.ext
    apply hp.2 y.val (Module.End.mem_eigenspace_iff.mp y.prop)
    intro x hx
    exact LinearMap.congr_fun hy (⟨x, Module.End.mem_eigenspace_iff.mpr hx⟩ : U)
  have l : finrank ℂ U ≤ finrank ℂ (Dual ℂ W) := finrank_le_finrank_of_injective hi
  have r : finrank ℂ W ≤ finrank ℂ (Dual ℂ U) := finrank_le_finrank_of_injective hj
  rw [Subspace.dual_finrank_eq] at l r
  exact le_antisymm l r

theorem skew_multiplicities (hs : B.IsSkewAdjoint H) (hn : B.Nondegenerate)
    (b : Basis ι ℂ V) (w : ι → ℤ) (hb : ∀ i, H (b i) = (w i : ℂ) • b i) (a : ℤ) :
    Fintype.card {i // w i = a} = Fintype.card {i // w i = -a} := by
  rw [← diagonal_multiplicity H b w hb, ← diagonal_multiplicity H b w hb, Int.cast_neg]
  exact opposite_dimension hs hn b w hb _

abbrev Paired (n d : ℕ) := (Fin n ⊕ Fin n) ⊕ Fin d

def pairedWeight {n d : ℕ} (z : Fin n → ℤ) : Paired n d → ℤ :=
  Sum.elim (Sum.elim z (-z)) (fun _ ↦ 0)

theorem skew_reindex {n d : ℕ} (hc : finrank ℂ V = 2*n+d) (hd : d ≤ 1)
    (hs : B.IsSkewAdjoint H) (hn : B.Nondegenerate)
    (b : Basis ι ℂ V) (w : ι → ℤ) (hb : ∀ i, H (b i) = (w i : ℂ) • b i) :
    ∃ (c : Basis (Paired n d) ℂ V) (z : Fin n → ℤ),
      ∀ i, H (c i) = (pairedWeight z i : ℂ) • c i := by
  have hcard : Fintype.card ι = 2*n+d := (finrank_eq_card_basis b).symm.trans hc
  obtain ⟨e, he, hz⟩ := pair_integer_weights hcard hd w (skew_multiplicities hs hn b w hb)
  let z : Fin n → ℤ := fun i ↦ w (e (.inl (.inl i)))
  refine ⟨b.reindex e.symm, z, fun i ↦ ?_⟩
  have hw : w (e i) = pairedWeight z i := by
    rcases i with (i | j)
    · rcases i with i | i
      · rfl
      · exact he i
    · exact hz j
  rw [Basis.reindex_apply, Equiv.symm_symm, hb, hw]

end BMSZ.Counting.DualGroup
