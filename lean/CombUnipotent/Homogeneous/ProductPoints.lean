import CombUnipotent.Homogeneous.CoordinateProduct

/-! # Evaluation characters of the product algebra -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]

variable {A : CoordAlg K X} {B : CoordAlg K Y} {C : CoordAlg K Z}

theorem product_left {f : X → K} (hf : f ∈ A) (B : CoordAlg K Y) :
    (fun p : X × Y ↦ f p.1) ∈ productRing A B := by
  rw [product_mem]
  refine ⟨(⟨f,hf⟩ : A) ⊗ₜ[K] (1 : B),fun x y ↦ ?_⟩
  rw [pair_tmul,map_one,mul_one]
  rfl

theorem product_right (A : CoordAlg K X) {g : Y → K} (hg : g ∈ B) :
    (fun p : X × Y ↦ g p.2) ∈ productRing A B := by
  rw [product_mem]
  refine ⟨(1 : A) ⊗ₜ[K] (⟨g,hg⟩ : B),fun x y ↦ ?_⟩
  rw [pair_tmul,map_one,one_mul]
  rfl

theorem AllPoints.prod (ha : AllPoints A) (hb : AllPoints B) :
    AllPoints (productRing A B) := by
  intro φ
  let q := (tensorEval A B).rangeRestrict
  let ψ := φ.comp q
  obtain ⟨x,hx⟩ := ha (ψ.comp Algebra.TensorProduct.includeLeft)
  obtain ⟨y,hy⟩ := hb (ψ.comp Algebra.TensorProduct.includeRight)
  refine ⟨(x,y),?_⟩
  apply AlgHom.ext
  intro f
  obtain ⟨t,rfl⟩ := (tensorEval A B).rangeRestrict_surjective f
  change pairEval (evalAt A x) (evalAt B y) t = ψ t
  rw [hx,hy,pair_unique]

theorem Separates.prod (ha : Separates A) (hb : Separates B) :
    Separates (productRing A B) := by
  intro x y he
  apply Prod.ext
  · apply ha
    exact AlgHom.ext (fun a ↦ DFunLike.congr_fun he ⟨_,product_left a.property B⟩)
  · apply hb
    exact AlgHom.ext (fun b ↦ DFunLike.congr_fun he ⟨_,product_right A b.property⟩)

end BMSZ.Homogeneous
