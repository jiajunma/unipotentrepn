import CombUnipotent.CountingProof.CartanRealization
import CombUnipotent.CountingProof.CartanCentralizer
import CombUnipotent.Orbit.OrthogonalOrbits

/-! # Isometric intertwiners and the determinant test
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots SignedPerm BMSZ.Orbit

variable {n d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {X Y : Module.End ℂ V}

theorem signed_intertwiner (a b : Basis (Paired n d) ℂ V)
    (x y : Fin n → ℤ)
    (ha : ∀ i j, C.B (a i) (a j) = standardGram C.ε i j)
    (hb : ∀ i j, C.B (b i) (b j) = standardGram C.ε i j)
    (hx : ∀ i, X (a i) = (pairedWeight x i : ℂ) • a i)
    (hy : ∀ i, Y (b i) = (pairedWeight y i : ℂ) • b i)
    (g : SignedPerm (Fin n)) (h : Sends g x y) :
    ∃ e ∈ C.isometryGroup, (∀ v, Y (e v) = e (X v)) ∧
      (C.ε = 1 → LinearMap.det e.toLinearMap = a.det b * parity g) := by
  obtain ⟨c, hc, hz, hd⟩ := signed_basis C.ε_sq C.B Y b y hb hy g x h
  obtain ⟨e, he, hv, ht⟩ := paired_isometry C.B X Y a c (pairedWeight x)
    (fun i j ↦ (ha i j).trans (hc i j).symm) hx hz
  refine ⟨e, he, hv, fun hε ↦ ?_⟩
  rw [ht, ← a.det_mul_det b c, hd hε]

theorem det_of_special_diagonal (h : SpecialOrbit C X Y) (hε : C.ε = 1)
    (b : Basis (Paired n 0) ℂ V) (z : Fin n → ℤ) (hn : ∀ i, z i ≠ 0)
    (hg : ∀ i j, C.B (b i) (b j) = standardGram 1 i j)
    (hb : ∀ i, X (b i) = (pairedWeight z i : ℂ) • b i)
    (e : V ≃ₗ[ℂ] V) (he : e ∈ C.isometryGroup) (hm : ∀ v, Y (e v) = e (X v)) :
    LinearMap.det e.toLinearMap = 1 := by
  obtain ⟨f, hf, hd, ht⟩ := h
  have hk := C.isometryGroup.mul_mem (C.isometryGroup.inv_mem hf) he
  have hc (v : V) : X ((f⁻¹ * e) v) = (f⁻¹ * e) (X v) := by
    apply f.injective
    change f (X (f.symm (e v))) = f (f.symm (e (X v)))
    rw [← ht, f.apply_symm_apply, f.apply_symm_apply, hm]
  have hu := centralizer_det C X b z hn hg hb _ hk hc
  have det := LinearMap.det_comp f.toLinearMap (f⁻¹ * e).toLinearMap
  change LinearMap.det (f * (f⁻¹ * e)).toLinearMap = _ at det
  rwa [mul_inv_cancel_left, hd hε, hu, one_mul] at det

theorem special_odd (h : Odd (finrank ℂ V)) (e : V ≃ₗ[ℂ] V)
    (he : e ∈ C.isometryGroup) (hm : ∀ v, Y (e v) = e (X v)) : SpecialOrbit C X Y := by
  let f := LinearEquiv.neg ℂ (M := V)
  have hf : f ∈ C.isometryGroup := by
    intro u v
    change C.B (-u) (-v) = _
    simp
  have hd : LinearMap.det f.toLinearMap = -1 := by
    have heq : f.toLinearMap = (-1 : ℂ) • (LinearMap.id : Module.End ℂ V) := by
      ext x
      simp [f]
    rw [heq, LinearMap.det_smul, LinearMap.det_id, mul_one, h.neg_one_pow]
  have hc (v : V) : X (f v) = f (X v) := map_neg X v
  obtain ⟨g, hg, hg', hp⟩ := positive_intertwiner (C := C) (G := C.isometryGroup)
    le_rfl (f := e) he hm (g := f) hf hd hc
  exact ⟨g, hg, fun _ ↦ hg', hp⟩

end BMSZ.Counting.DualGroup
