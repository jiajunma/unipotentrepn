import CombUnipotent.Analysis.IntegralGoodRank

/-! # Support under a surjection of symbol algebras -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.SectionTen.Moment Module
open scoped Classical

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N]
    {φ : A →ₐ[ℂ] B} {e : M ≃ₗ[ℂ] N}

/-- The same vector space in two coordinate algebras. The larger
symbol algebra acts through the smaller one. -/
structure Descent (φ : A →ₐ[ℂ] B) (e : M ≃ₗ[ℂ] N) [Module A M] [Module B N] : Prop where
  onto : Function.Surjective φ
  compatible : ∀ a x, e (a • x) = φ a • e x

def primeOver (φ : A →ₐ[ℂ] B) (p : PrimeSpectrum B) : PrimeSpectrum A :=
  ⟨p.asIdeal.comap φ.toRingHom,Ideal.comap_isPrime _ _⟩

namespace Descent
variable (h : Descent φ e)
include h

omit [IsScalarTower ℂ A M] [IsScalarTower ℂ B N] in
theorem on_prime (p : PrimeSpectrum B) :
    primeOver φ p ∈ support A M ↔ p ∈ support B N := by
  rw [mem_support_iff_exists_annihilator,mem_support_iff_exists_annihilator]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨e x,fun b hb ↦ ?_⟩
    obtain ⟨a,rfl⟩ := h.onto b
    apply hx
    rw [Submodule.mem_annihilator_span_singleton] at hb ⊢
    exact e.injective (by rw [h.compatible,hb,map_zero])
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  refine ⟨x,fun a ha ↦ ?_⟩
  apply hy
  rw [Submodule.mem_annihilator_span_singleton] at ha ⊢
  change φ a • e x = 0
  rw [← h.compatible,ha,map_zero]

omit [IsScalarTower ℂ A M] [IsScalarTower ℂ B N] in
theorem support_image :
    support A M = primeOver φ '' support B N := by
  refine Set.Subset.antisymm ?_ (Set.image_subset_iff.mpr fun p hp ↦ (h.on_prime p).mpr hp)
  intro q hq
  have hk : RingHom.ker φ.toRingHom ≤ q.asIdeal := by
    obtain ⟨x,hx⟩ := mem_support_iff_exists_annihilator.mp hq
    intro a ha
    apply hx
    rw [Submodule.mem_annihilator_span_singleton]
    have h0 : φ a = 0 := RingHom.mem_ker.mp ha
    exact e.injective (by rw [h.compatible,h0,zero_smul,map_zero])
  let p : PrimeSpectrum B := ⟨q.asIdeal.map φ.toRingHom,
    Ideal.map_isPrime_of_surjective h.onto hk⟩
  have he : primeOver φ p = q := by
    apply PrimeSpectrum.ext
    exact (Ideal.comap_map_of_surjective φ.toRingHom h.onto q.asIdeal).trans
      (sup_eq_left.mpr hk)
  exact ⟨p,(h.on_prime p).mp (he.symm ▸ hq),he⟩

end Descent

end BMSZ.Theory.LeviExtension
