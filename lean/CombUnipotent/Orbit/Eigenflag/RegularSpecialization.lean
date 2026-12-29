import CombUnipotent.Orbit.Eigenflag.PolynomialHull
import CombUnipotent.Orbit.Eigenflag.EvaluateVector
import CombUnipotent.Orbit.Eigenflag.RegularDeterminant

/-! # Specializing regular families by principal neighbourhoods -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap
variable {σ : Type*} {E V W : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {S : Set E} {a : σ → TrivSqZeroExt ℂ ℂ}
  {f : E → ℂ} {t : TrivSqZeroExt ℂ ℂ} {z : E}

variable {τ : Type*} {u : V ≃ₗ[ℂ] (τ → ℂ)} {F G : E → V} {Z : Set V}

/-- A set meets every principal neighbourhood of zero. -/
def meets_origin (e : E ≃ₗ[ℂ] (σ → ℂ)) (S : Set E) : Prop :=
  ∀ P : E → Prop, near_zero e P → ∃ y ∈ S, P y

theorem meets_origin.restrict {T : Set E} {P : E → Prop} (h : meets_origin e S)
    (hp : near_zero e P) (ht : ∀ y ∈ S, P y → y ∈ T) : meets_origin e T := by
  intro Q hq
  obtain ⟨y,hy,ha,hb⟩ := h _ (hp.and hq)
  exact ⟨y,ht y hy ha,hb⟩

theorem regular.origin_zero (hf : regular e f) (hs : meets_origin e S)
    (hz : ∀ y ∈ S, f y = 0) : f 0 = 0 := by
  by_contra he
  obtain ⟨y,hy,hn⟩ := hs _ (hf.nonzero he)
  exact hn (hz y hy)

theorem regular_vector.origin_eq (hf : regular_vector e F) (hg : regular_vector e G)
    (hs : meets_origin e S) (he : ∀ y ∈ S, F y = G y) : F 0 = G 0 := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub]
  exact (regular.sub (hf l) (hg l)).origin_zero hs (fun y hy ↦ by rw [he y hy,sub_self])

theorem regular_vector.hull (hf : regular_vector e F)
    (hs : meets_origin e S) (he : ∀ y ∈ S, F y ∈ Z) : in_hull u Z (F 0) := by
  intro p hp
  have hu (i : τ) := hf ((LinearMap.proj i) ∘ₗ u.toLinearMap)
  have hv := rational_value.substitute (e := e) (x := (0 : σ → ℂ))
    (F := fun y ↦ u (F y)) (z := u (F 0)) hu p
  exact hv.regular.origin_zero hs (fun y hy ↦ hp _ (he y hy))

end BMSZ.Orbit.Eigenflag
