import CombUnipotent.Theory.OrthogonalCartanActive

/-! # Parity is forced by the actual special orthogonal normalizer -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

variable {n r : ℕ}

variable {v : (orthogonal n (n+r)).realGroup} {q : Torus n → Torus n}

theorem active_pair (h : CarriesAxis v q) (x y : Plane n) :
    pair (active h x) (active h y) = pair x y := by
  have hu (z : Plane n) : v.val (witt n r (z,0)) = witt n r (active h z,0) := by
    rw [← active_map h z]
    exact ((witt n r).apply_symm_apply _).symm
  have hb := v.property.1 (witt n r (x,0)) (witt n r (y,0))
  rw [hu,hu,witt_form,witt_form] at hb
  exact mul_left_cancel₀ two_ne_zero (sub_left_inj.mp hb)

theorem det_zero {v : (orthogonal n (n+0)).realGroup} (h : CarriesAxis (r:=0) v id) :
    LinearMap.det v.val.toLinearMap = 1 := by
  have hi : (inWitt v).toLinearMap =
      (active h).toLinearMap.prodMap (LinearMap.id : Module.End ℂ (Coord 0)) := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    rw [show y = 0 from Subsingleton.elim _ _]
    exact active_map h x
  have hd : LinearMap.det (inWitt v).toLinearMap = LinearMap.det v.val.toLinearMap :=
    LinearMap.det_conj _ (witt n 0).symm
  rw [← hd,hi,LinearMap.det_prodMap,LinearMap.det_id,mul_one]
  exact centralizes (active_carries h) (active_pair h)

theorem parity (h : CarriesAxis v q) (hv : LinearMap.det v.val.toLinearMap = 1)
    (hr : r = 0 ∨ r = 1) :
    ∃ g : SignedPerm (Fin n), (r = 1 ∨ g ∈ SignedPerm.even _) ∧ ∀ a, q a = pull g a := by
  obtain ⟨g,hg⟩ := signed h
  refine ⟨g,?_,hg⟩
  rcases hr with rfl|rfl
  · let k := representative g 0
    have hc : CarriesAxis (r:=0) (k⁻¹*v) id := by
      intro a
      rw [mul_assoc,h,hg,← mul_assoc,← mul_assoc]
      congr 1
      rw [id_eq,inv_mul_eq_iff_eq_mul,← mul_assoc,show k * _ = _ from action g a,mul_inv_cancel_right]
    have hd := det_zero hc
    have hk : LinearMap.det k.val.toLinearMap = 1 := calc
      _ = LinearMap.det k.val.toLinearMap * LinearMap.det (k⁻¹*v).val.toLinearMap := by
        rw [hd,mul_one]
      _ = LinearMap.det (k * (k⁻¹*v)).val.toLinearMap := (map_mul LinearMap.det _ _).symm
      _ = 1 := by rw [mul_inv_cancel_left,hv]
    exact (determinant_one g (r:=0) (.inl rfl)).mp hk
  exact .inl rfl

end BMSZ.Theory.OrthogonalCartan
