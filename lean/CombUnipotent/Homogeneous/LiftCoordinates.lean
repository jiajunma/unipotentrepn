import CombUnipotent.Homogeneous.RegularFamily
import CombUnipotent.Homogeneous.ProductPull

/-! # Testing regular functions after a surjective parametrization -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical

variable {K X Y Z : Type*} [Field K] {A : CoordAlg K X} {B : CoordAlg K Y}
  {C : CoordAlg K Z} {p : X → Y}

/-- Precomposition with the given parametrization. -/
def precompose (K : Type*) [Field K] (p : X → Y) : (Y → K) →ₐ[K] (X → K) where
  toFun f x := f (p x)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The image of a coordinate algebra on any space mapping to its point set. -/
def liftRing (B : CoordAlg K Y) (p : X → Y) : CoordAlg K X := B.map (precompose K p)

theorem lift_mem {f : X → K} : f ∈ liftRing B p ↔
    ∃ a : B, ∀ x, a.val (p x) = f x := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,fun x ↦ rfl⟩
  rintro ⟨a,ha⟩
  exact ⟨_,a.property,funext ha⟩

theorem lift_pull (B : CoordAlg K Y) (p : X → Y) : RegularPull (liftRing B p) B p :=
  fun _ h ↦ ⟨_,h,rfl⟩

theorem lift_regular (hp : Function.Surjective p) (f : Y → K) (x : X) :
    RegAt B f (p x) ↔ RegAt (liftRing B p) (fun t ↦ f (p t)) x := by
  refine ⟨fun h ↦ h.pull (lift_pull B p),?_⟩
  rintro ⟨a,b,hb,he⟩
  obtain ⟨c,hc⟩ := lift_mem.mp a.property
  obtain ⟨d,hd⟩ := lift_mem.mp b.property
  refine ⟨c,d,by rwa [hd],fun y ↦ ?_⟩
  obtain ⟨t,rfl⟩ := hp y
  rw [hc,hd,he]

theorem product_lift (C : CoordAlg K Z) (B : CoordAlg K Y) (p : X → Y) :
    productRing C (liftRing B p) =
      liftRing (productRing C B) (fun t : Z × X ↦ (t.1,p t.2)) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨n,a,b,he⟩ := product_split hf
    choose c hc using fun i ↦ lift_mem.mp (b i).property
    let g := ∑ i, (fun t : Z × Y ↦ (a i).val t.1 * (c i).val t.2)
    have hg : g ∈ productRing C B := (productRing C B).sum_mem fun i _ ↦
      (productRing C B).mul_mem (product_left (a i).property B) (product_right C (c i).property)
    refine lift_mem.mpr ⟨⟨g,hg⟩,?_⟩
    rintro ⟨z,x⟩
    change g (z,p x) = f (z,x)
    simp only [g,Finset.sum_apply,hc,he]
  rintro _ ⟨a,ha,rfl⟩
  exact ((RegularPull.id C).prod (lift_pull B p)) ha

end BMSZ.Homogeneous
