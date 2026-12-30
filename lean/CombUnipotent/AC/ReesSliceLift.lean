import CombUnipotent.AC.SliceBasis

/-! # Lift a slice polynomial simultaneously to two operator images
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Affine
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    {A R S : Type} [Ring A] [Algebra ℂ A] [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]

theorem slice_lift (σ : A →ₐ[ℂ] R) (τ : A →ₐ[ℂ] S)
    (ι : RingOf Q →ₐ[ℂ] R) (μ : RingOf Q →ₐ[ℂ] S)
    (h : ∀ l, ∃ a : A, ι (coordinate Q l) = σ a ∧ μ (coordinate Q l) = τ a)
    (z : RingOf Q) : ∃ a : A, ι z = σ a ∧ μ z = τ a := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanish Q) z
  change ∃ a : A, ι (restrict Q f) = σ a ∧ μ (restrict Q f) = τ a
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨algebraMap ℂ A c,?_⟩
    rw [← MvPolynomial.algebraMap_eq,(restrict Q).commutes,ι.commutes,μ.commutes,
      σ.commutes,τ.commutes]
    exact ⟨rfl,rfl⟩
  | add f g hf hg =>
    obtain ⟨a,h₁,h₂⟩ := hf
    obtain ⟨b,h₃,h₄⟩ := hg
    exact ⟨a+b,by simp only [map_add,h₁,h₂,h₃,h₄,and_self]⟩
  | mul_X f l hf =>
    obtain ⟨a,h₁,h₂⟩ := hf
    obtain ⟨b,h₃,h₄⟩ := h l
    refine ⟨a*b,?_⟩
    simp only [map_mul,h₁,h₂]
    change σ a * ι (coordinate Q l) = _ ∧ τ a * μ (coordinate Q l) = _
    rw [h₃,h₄]
    exact ⟨rfl,rfl⟩

end BMSZ.AC.Rees
