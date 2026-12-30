import CombUnipotent.AC.TensorLength

/-! # Equality of the filtered images in every integer degree -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra Counting.Continuation
open scoped Classical TensorProduct
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {W : Type} [Ring W] [Algebra ℂ W]
  {L : Type} [LieRing L] [LieAlgebra ℂ L] {B : Type} [Ring B] [Algebra ℂ B]
  (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] W)
  (π : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] B)
  (J : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ L))
  (ker : ∀ u, u ∈ J ↔ π u = 0) (onto : Function.Surjective π)
  [FiniteDimensional ℂ L] (F : ℕ → Submodule ℂ W)

/-- The PBW filtration on the source quotient, doubled only in the tensor degree. -/
def quotientWords (j : ℕ) : Submodule ℂ B :=
  ((AV.enveloping L).filt.V^j).map π.toLinearMap

def tensorLevel (n : ℕ) : Submodule ℂ (W ⊗[ℂ] B) :=
  Submodule.span ℂ {x | ∃ i j, i+2*j ≤ n ∧ ∃ w ∈ F i, ∃ b ∈ quotientWords π j,
    w ⊗ₜ[ℂ] b = x}

def imageLevel (n : ℕ) : Submodule ℂ (TensorSpace ρ π) :=
  (tensorLevel π F n).map (project (diagonalIdeal ρ π))

theorem tensor_level_pure (n i j : ℕ) (h : i+2*j ≤ n) {w : W} (hw : w ∈ F i)
    {b : B} (hb : b ∈ quotientWords π j) : tensorClass ρ π w b ∈ imageLevel ρ π F n :=
  ⟨_,Submodule.subset_span ⟨i,j,h,w,hw,b,hb,rfl⟩,rfl⟩

theorem unit_level : (1 : B) ∈ quotientWords π 0 := by
  refine ⟨1,?_,map_one π⟩
  rw [pow_zero]
  exact Submodule.one_le.mp le_rfl

theorem insert_level (n : ℕ) :
    ((F n).map (project (incoming ρ J))).map (insertUnit ρ π J ker) ≤
      imageLevel ρ π F n := by
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  rw [insert_apply]
  exact tensor_level_pure ρ π F n n 0 (by omega) hw (unit_level π)

variable (unit : 1 ≤ F 0) (mono : Monotone F)
  (mul : ∀ i j, F i * F j ≤ F (i+j))
  (hρ : ∀ z : L, ρ (ι ℂ z) ∈ F 2)

include unit mono mul hρ in
theorem eliminate_level (n : ℕ) :
    (imageLevel ρ π F n).map (eliminate ρ π J ker onto) ≤ (F n).map (project (incoming ρ J)) := by
  rw [imageLevel,tensorLevel,Submodule.map_le_iff_le_comap,Submodule.map_le_iff_le_comap,Submodule.span_le]
  rintro _ ⟨i,j,h,w,hw,_,⟨u,hu,rfl⟩,rfl⟩
  change eliminate ρ π J ker onto (tensorClass ρ π w (π u)) ∈ (F n).map (project (incoming ρ J))
  rw [eliminate_pure]
  exact ⟨_,mono (show 2*j+i ≤ n by omega)
    (mul _ _ (Submodule.mul_mem_mul (quadratic_word ρ F unit mono mul hρ j hu) hw)),rfl⟩

include unit mono mul hρ in
theorem tensor_filtration (n : ℕ) :
    (imageLevel ρ π F n).map (tensor_equiv ρ π J ker onto).toLinearMap =
      (F n).map (project (incoming ρ J)) := by
  apply le_antisymm (eliminate_level ρ π J ker onto F unit mono mul hρ n)
  intro y hy
  exact ⟨_,insert_level ρ π J ker F n ⟨y,hy,rfl⟩,eliminate_insert ρ π J ker onto y⟩

end BMSZ.AC.IdealTransfer
