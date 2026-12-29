import CombUnipotent.Homogeneous.ProductPoints
import CombUnipotent.Homogeneous.RegularPull

/-! # Coordinates and point fibres of a product -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]

variable {A : CoordAlg K X} {B : CoordAlg K Y} {C : CoordAlg K Z}

theorem RegularPull.fst (A : CoordAlg K X) (B : CoordAlg K Y) :
    RegularPull (productRing A B) A Prod.fst := fun _ h ↦ product_left h B

theorem RegularPull.snd (A : CoordAlg K X) (B : CoordAlg K Y) :
    RegularPull (productRing A B) B Prod.snd := fun _ h ↦ product_right A h

theorem RegularPull.prod {W : Type*} {D : CoordAlg K W} {f : X → Z} {g : Y → W}
    (hf : RegularPull A C f) (hg : RegularPull B D g) :
    RegularPull (productRing A B) (productRing C D) (fun p ↦ (f p.1,g p.2)) :=
  (hf.comp (RegularPull.fst A B)).pair (hg.comp (RegularPull.snd A B))

theorem product_le {A' : CoordAlg K X} {B' : CoordAlg K Y} (ha : A ≤ A') (hb : B ≤ B') :
    productRing A B ≤ productRing A' B' :=
  fun _ h ↦ (RegularPull.prod (show RegularPull A' A (fun x ↦ x) from fun _ hh ↦ ha hh)
    (show RegularPull B' B (fun y ↦ y) from fun _ hh ↦ hb hh)) h

theorem product_fibres {x x' : X} {y y' : Y} :
    evalAt (productRing A B) (x,y) = evalAt (productRing A B) (x',y') ↔
      evalAt A x = evalAt A x' ∧ evalAt B y = evalAt B y' := by
  constructor
  · intro h
    exact ⟨AlgHom.ext (fun a ↦ DFunLike.congr_fun h ⟨_,product_left a.property B⟩),
      AlgHom.ext (fun b ↦ DFunLike.congr_fun h ⟨_,product_right A b.property⟩)⟩
  · rintro ⟨hx,hy⟩
    apply AlgHom.ext
    intro f
    obtain ⟨t,ht⟩ := (product_mem A B f.val).mp f.property
    rw [evalAt_apply,evalAt_apply,← ht,← ht,hx,hy]

theorem product_split {f : X × Y → K} (hf : f ∈ productRing A B) :
    ∃ (n : ℕ) (a : Fin n → A) (b : Fin n → B),
      ∀ x y, f (x,y) = ∑ i, (a i).val x * (b i).val y := by
  obtain ⟨t,ht⟩ := (product_mem A B f).mp hf
  obtain ⟨n,a,b,rfl⟩ := TensorProduct.exists_sum_tmul_eq t
  refine ⟨n,a,b,fun x y ↦ ?_⟩
  rw [← ht,map_sum]
  simp only [pair_tmul,evalAt_apply]

end BMSZ.Homogeneous
