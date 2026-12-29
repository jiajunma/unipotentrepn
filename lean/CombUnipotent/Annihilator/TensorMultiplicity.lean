import CombUnipotent.Annihilator.TensorLocal
import CombUnipotent.Annihilator.TensorSlice
import CombUnipotent.Annihilator.GeneralSeries

/-! # Computing a tensor weight multiplicity in two filtrations -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall TensorCoordinates
open scoped Classical

namespace Products
variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I : Type} {A : I → Fibre D.U} (P : Products T A) (f : T.F) (i : I)
  {n : ℕ} (e : Basis (Fin n) ℂ (T.obj f).V) (w : Fin n → B.Weight)

theorem prefix_sum (d : Fin n → ℕ) (k : ℕ) (hk : k < n) :
    (∑ j, if j.val < k+1 then d j else 0) =
      (∑ j, if j.val < k then d j else 0) + d ⟨k,hk⟩ := by
  let r : Fin n := ⟨k,hk⟩
  have he (j : Fin n) :
      (if j.val < k+1 then d j else 0) =
        (if j.val < k then d j else 0) + (if j = r then d j else 0) := by
    simp only [show j = r ↔ j.val = k from Fin.ext_iff]
    split_ifs <;> omega
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem prefix_dim (h : ∀ H : B.h, Triangular e ((T.obj f).d (D.gen H.val)) (fun a ↦ w a H))
    (hf : B.CartanFinite (P.obj f i)) (hd : B.DiscreteWeights (A i))
    (μ : B.Weight) (k : ℕ) (hk : k ≤ n) :
    FiniteDimensional ℂ (P.prefix f i e k ⊓ B.general (P.obj f i) μ :
      Submodule ℂ (P.obj f i).V) ∧
    finrank ℂ (P.prefix f i e k ⊓ B.general (P.obj f i) μ : Submodule ℂ (P.obj f i).V) =
      ∑ j, if j.val < k then finrank ℂ (B.spaceAt (A i) (μ-w j)) else 0 := by
  induction k with
  | zero =>
    rw [P.prefix_zero,bot_inf_eq]
    exact ⟨inferInstance,by simp⟩
  | succ k ih =>
    have hu := ih (by omega)
    obtain ⟨⟨ι,b,ω,hb⟩,hn⟩ := hd
    have hv := (P.coord_layer f i e w h ⟨k,hk⟩).dimension hf hb
      (P.prefix_le f i e (Nat.le_succ k)) μ (hn _) hu.1
    rw [hu.2] at hv
    rw [prefix_sum (fun j ↦ finrank ℂ (B.spaceAt (A i) (μ-w j))) k hk]
    exact hv

theorem tensor_multiplicity (hl : B.LocallyFinite (A i))
    (hd : ∀ j, B.DiscreteWeights (A j)) (μ : B.Weight) :
    ((P.factors f i).map fun j ↦ finrank ℂ (B.spaceAt (A j) μ)).sum =
      ((T.weights f).map fun a ↦ finrank ℂ (B.spaceAt (A i) (μ-a.val))).sum := by
  obtain ⟨n,e,w,hw,h⟩ := T.valid f
  have hf := P.cartan_finite f i hl
  have hs := (Flag.general_series hf hd μ (P.series f i)).2
  have ht := (P.prefix_dim f i e (fun j ↦ (w j).val) h hf (hd i) μ n le_rfl).2
  rw [P.prefix_full] at ht
  rw [← hs,ht,hw,Multiset.map_map]
  exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left j.isLt

end Products
end BMSZ.Counting.Continuation.AV
