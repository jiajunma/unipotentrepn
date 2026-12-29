import CombUnipotent.Symmetric.MarkedPlaneFrames
import CombUnipotent.Symmetric.MarkedPlaneTangent

/-! # A compact subgroup for opposite quaternionic root spaces -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Orbit
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {x : Marked n}
  {B : Basis (Fin n) ℂ V} {i j : Fin n} {X : LinearData true V}

theorem commonCompact_of_subgroup (B : Basis (Fin n) ℂ V) (hij : i ≠ j)
    (G : Subgroup (V ≃ₗ[ℂ] V)) (hm : ∀ p, planeAction B hij p ∈ G) :
    letI := Frame.matrixTopology B
    commonCompact G.subtype 1 B (root B i j) := by
  let := Frame.matrixTopology B
  let f : UnitBlock →* G :=
    { toFun := fun p ↦ ⟨planeAction B hij p, hm p⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun p q ↦ Subtype.ext (map_mul (planeAction B hij) p q) }
  have hc : Continuous (planeAction B hij) := continuous_induced_rng.mpr (plane_action_continuous B hij)
  exact commonCompact_of_plane B hij f (hc.subtype_mk hm) (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem quaternionic_plane (h : x.LinearFrame X B) (hij : i ≠ j)
    (hp : x.partner i = j) (hi : X.J (B i) = B j) (p : UnitBlock) :
    planeAction B hij p ∈ X.group := by
  have hj : X.J (B j) = -B i := by
    rw [← hi, X.square]
    simp [jsign]
  let f := planeAction B hij p
  have he : X.J.comp f.toLinearMap = f.toLinearMap.comp X.J := by
    apply B.ext
    intro k
    change X.J (f.toLinearMap (B k)) = f.toLinearMap (X.J (B k))
    unfold f
    rw [plane_linear]
    have hJ := plane_intertwines X.J (B i) (B j) hi hj p.val.1 p.val.2
    by_cases hki : k = i
    · subst k
      rw [plane_first B hij, hi, plane_second B hij]
      exact hJ.1
    by_cases hkj : k = j
    · subst k
      rw [plane_second B hij, hj, map_neg, plane_first B hij]
      exact hJ.2
    have hpj : x.partner j = i := by rw [← hp, x.twice]
    have ki : x.partner k ≠ i := by
      intro e
      apply hkj
      rw [← x.twice k, e, hp]
    have kj : x.partner k ≠ j := by
      intro e
      apply hki
      rw [← x.twice k, e, hpj]
    obtain ⟨c, hc⟩ := h k
    rw [plane_outside B hki hkj, hc, map_smul, plane_outside B ki kj]
  exact fun v ↦ DFunLike.congr_fun he v

theorem quaternionic_compact (h : x.LinearFrame X B) (hij : i ≠ j) (hp : x.partner i = j) :
    letI := Frame.matrixTopology B
    commonCompact X.group.subtype 1 B (root B i j) := by
  let := Frame.matrixTopology B
  obtain ⟨t, hi, _⟩ := normalize_exchanged h hij hp
  have hC := commonCompact_of_subgroup (B.unitsSMul t) hij X.group
    (quaternionic_plane (linear_frame_scale h t) hij hp hi)
  rw [Frame.matrixTopology_eq (B.unitsSMul t) B] at hC
  exact commonCompact_of_scale B hij _ t (scaled_basis B t) hC

end BMSZ.Counting.Symmetric.Marked.Cartan
