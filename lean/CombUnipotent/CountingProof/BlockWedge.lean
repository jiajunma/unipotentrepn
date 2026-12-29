import CombUnipotent.CountingProof.BlockFrame
import CombUnipotent.CountingProof.BlockVolume
import CombUnipotent.CountingProof.BlockOrder

/-! # The wedge of the given block volumes in the original standard space
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit.Orientation
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

theorem joint_wedge {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {m n : ℕ} (a c : Basis (Fin m) ℂ V) (b d : Basis (Fin n) ℂ W)
    (ha : a.det c = 1) (hb : b.det d = 1)
    (e : (V × W) →ₗ[ℂ] U) (F : U [⋀^Fin (m+n)]→ₗ[ℂ] ℂ) :
  F (e ∘ Standard.jointBasis c d) = F (e ∘ Standard.jointBasis a b) := by
  have h := (wedge_iff (Standard.jointBasis a b) (Standard.jointBasis c d)).mpr (by
    rw [joint_det a b c d, ha, hb, one_mul])
  exact h (F.compLinearMap e)

variable {r s m n k : ℕ} {f : Family} {V : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {D : Model k f V} (A : Triple D)

/-- Concatenation realizes the exterior product in the original space. -/
def blockVolume (a : Basis (Fin r) ℂ (badBlock A)) (b : Basis (Fin s) ℂ (goodBlock A)) :
    Basis (Fin (r+s)) ℂ V :=
  (Standard.jointBasis a b).map (blockSum A)

theorem blockVolume_eq (a : Basis (Fin r) ℂ (badBlock A)) (b : Basis (Fin s) ℂ (goodBlock A)) :
    ⇑(blockVolume A a b) = Fin.append (fun i ↦ (a i).val) (fun i ↦ (b i).val) := by
  funext i
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := r) (n := s)).surjective i
  cases i with
  | inl i =>
    change blockVolume A a b (i.castAdd s) = _
    rw [blockVolume, Basis.map_apply, Standard.joint_left]
    change (a i).val + 0 = Fin.append (fun i ↦ (a i).val) (fun i ↦ (b i).val) (i.castAdd s)
    rw [add_zero, Fin.append_left]
  | inr i =>
    change blockVolume A a b (Fin.natAdd r i) = _
    rw [blockVolume, Basis.map_apply, Standard.joint_right]
    change 0 + (b i).val = Fin.append (fun i ↦ (a i).val) (fun i ↦ (b i).val) (Fin.natAdd r i)
    rw [zero_add, Fin.append_right]

theorem blockVolume_unit (ho : formKind f = .orthogonal) (hr : Even r)
    (a : Basis (Fin r) ℂ (badBlock A)) (b : Basis (Fin s) ℂ (goodBlock A))
    (ha : top (blockGram D (fun i ↦ (a i).val)) = 1)
    (hb : top (blockGram D (fun i ↦ (b i).val)) = 1) :
    top (blockGram D (blockVolume A a b)) = 1 := by
  rw [blockVolume_eq, block_top A ho hr _ _ (fun i ↦ (a i).prop) (fun i ↦ (b i).prop),
    ha, hb, one_mul]

theorem blockVolume_change
    (a c : Basis (Fin r) ℂ (badBlock A)) (b d : Basis (Fin s) ℂ (goodBlock A))
    (ha : a.det c = 1) (hb : b.det d = 1) (F : V [⋀^Fin (r+s)]→ₗ[ℂ] ℂ) :
    F (blockVolume A c d) = F (blockVolume A a b) := by
  simp only [blockVolume, Basis.coe_map]
  exact
    joint_wedge a c b d ha hb (blockSum A).toLinearMap F

theorem shuffle_basis (a : Basis (Paired m 0) ℂ (badBlock A))
    (b : Basis (Paired n 0) ℂ (goodBlock A)) (i : Fin (2*m+2*n)) :
    ((blockBasis A a b).reindex (flagOrder m n)) (blockShuffle m n i) =
      blockVolume A (a.reindex (orderedPairs m)) (b.reindex (orderedPairs n)) i := by
  rw [blockVolume_eq]
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 2*m) (n := 2*n)).surjective i
  cases i with
  | inl i =>
    obtain ⟨i, rfl⟩ := (orderedPairs m).surjective i
    rw [finSumFinEquiv_apply_left, shuffle_left, Fin.append_left,
      Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, block_left]
  | inr i =>
    obtain ⟨i, rfl⟩ := (orderedPairs n).surjective i
    rw [finSumFinEquiv_apply_right, shuffle_right, Fin.append_right,
      Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, block_right]

end BMSZ.Counting.DualGroup
