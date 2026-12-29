import CombUnipotent.Analysis.HeisenbergAverages
import CombUnipotent.Analysis.SchwartzCharacters
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Extensions of the Heisenberg representation

Two covariant representations by continuous linear automorphisms differ
by a character. Agreement on one nonzero vector over a subgroup detecting
characters suffices for equality on the full semidirect product.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open SemidirectProduct

variable {l : ℕ} {G : Type*} [Group G]

/-- The Schrödinger representation with the inverse included. -/
def schrodinger (l : ℕ) : Point l →* (Model l ≃L[ℂ] Model l) where
  toFun := action
  map_one' := ContinuousLinearEquiv.ext (funext fun u ↦ rho_one u)
  map_mul' a b := ContinuousLinearEquiv.ext (funext (rho_mul a b))

namespace Extension

def Covariant (α : G →* MulAut (Point l)) (π : G →* (Model l ≃L[ℂ] Model l)) :=
  ∀ g a u, π g (rho a u) = rho (α g a) (π g u)

variable {α : G →* MulAut (Point l)} {π τ : G →* (Model l ≃L[ℂ] Model l)}

theorem Covariant.scalar (hp : Covariant α π) (ht : Covariant α τ) (g : G) :
    ∃ c : ℂ, ∀ u, π g u = c • τ g u := by
  let S := (τ g).symm.toContinuousLinearMap.comp (π g).toContinuousLinearMap
  have he (u) : τ g (S u) = π g u := (τ g).apply_symm_apply _
  obtain ⟨c,hc⟩ := continuous_commutant S fun a u ↦ by
    apply (τ g).injective
    rw [he,ht,he,hp]
  exact ⟨c,fun u ↦ by rw [← he u,hc,map_smul]⟩

theorem Covariant.character (hp : Covariant α π) (ht : Covariant α τ) :
    ∃ χ : G →* ℂ, ∀ g u, π g u = χ g • τ g u := by
  choose c h using hp.scalar ht
  let v := Vacuum.vector l
  have hn (g : G) : τ g v ≠ 0 :=
    (map_ne_zero_iff _ (τ g).injective).mpr (vector_nonzero l)
  have hm (g k : G) : c (g*k) = c g * c k := by
    apply smul_left_injective ℂ (hn (g*k))
    dsimp only
    rw [← h,map_mul,map_mul]
    change π g (π k v) = _ • τ g (τ k v)
    rw [h,h,map_smul,smul_smul]
  have ho : c 1 = 1 := by
    apply smul_left_injective ℂ (hn 1)
    dsimp only
    rw [← h,one_smul,map_one,map_one]
  exact ⟨⟨⟨c,ho⟩,hm⟩,h⟩

theorem Covariant.unique (hp : Covariant α π) (ht : Covariant α τ)
    {K : Subgroup G} (hk : Kernel.Determines K) {v : Model l} (hv : v ≠ 0)
    (agree : ∀ k ∈ K, π k v = τ k v) : π = τ := by
  obtain ⟨χ,hχ⟩ := hp.character ht
  have e := hk χ fun k he ↦ by
    apply smul_left_injective ℂ ((map_ne_zero_iff _ (τ k).injective).mpr hv)
    dsimp only
    rw [← hχ,one_smul,agree k he]
  exact MonoidHom.ext fun g ↦ ContinuousLinearEquiv.ext <| funext fun u ↦
    (hχ g u).trans (by rw [e,one_smul])

theorem Covariant.conj (hp : Covariant α π) (g : G) :
    (schrodinger l).comp (α g).toMonoidHom =
      (MulAut.conj (π g)).toMonoidHom.comp (schrodinger l) := by
  refine MonoidHom.ext fun a ↦ ContinuousLinearEquiv.ext (funext fun u ↦ ?_)
  change rho (α g a) u = π g (rho a ((π g).symm u))
  rw [hp,ContinuousLinearEquiv.apply_symm_apply]

/-- The extension acts by the normal factor after the acting factor. -/
def extend (hp : Covariant α π) :
    Point l ⋊[α] G →* (Model l ≃L[ℂ] Model l) :=
  SemidirectProduct.lift (schrodinger l) π hp.conj

/-- The group law of the semidirect product forces covariance. -/
theorem covariance (σ : Point l ⋊[α] G →* (Model l ≃L[ℂ] Model l))
    (hρ : σ.comp inl = schrodinger l) :
    Covariant α (σ.comp inr) := by
  intro g a u
  have e : (inr g : Point l ⋊[α] G) * inl a = inl (α g a) * inr g := by
    rw [inl_aut,map_inv,inv_mul_cancel_right]
  have h := congrArg σ e
  rw [map_mul,map_mul,← MonoidHom.comp_apply (g := σ) (f := inl) a,hρ,
    ← MonoidHom.comp_apply (g := σ) (f := inl) (α g a),hρ] at h
  exact DFunLike.congr_fun h u

/-- Unique extension with a prescribed action on one vector. -/
theorem unique (hp : Covariant α π) {K : Subgroup G} (hk : Kernel.Determines K)
    {v : Model l} (hv : v ≠ 0) (ζ : G → ℂ) (hz : ∀ k ∈ K, π k v = ζ k • v) :
    ∃! σ : Point l ⋊[α] G →* (Model l ≃L[ℂ] Model l),
      σ.comp inl = schrodinger l ∧ ∀ k ∈ K, σ (inr k) v = ζ k • v := by
  have hr : (extend hp).comp inr = π := SemidirectProduct.lift_comp_inr _ _ _
  have hl : (extend hp).comp inl = schrodinger l := SemidirectProduct.lift_comp_inl _ _ _
  refine ⟨extend hp,⟨hl,fun k h ↦ ?_⟩,fun σ h ↦ ?_⟩
  · change ((extend hp).comp inr) k v = _
    rw [hr,hz k h]
  · apply SemidirectProduct.hom_ext (h.1.trans hl.symm)
    rw [hr]
    exact (covariance σ h.1).unique hp hk hv fun k hK ↦ (h.2 k hK).trans (hz k hK).symm

end Extension
end BMSZ.Analysis.Heisenberg
