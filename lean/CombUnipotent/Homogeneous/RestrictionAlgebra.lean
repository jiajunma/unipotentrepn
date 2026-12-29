import CombUnipotent.Homogeneous.ImageCoordinates

/-! # Restricting a coordinate algebra to a closed subset -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {ι κ : Type*} {A : CoordAlg K X} {χ : A →ₐ[K] K} {r : X → ι → K}
variable {B : CoordAlg K Y} {p : X → Y} {s : Y → ι → K}

def RegularPull.toAlgHom (h : RegularPull A B p) : B →ₐ[K] A where
  toFun f := ⟨_,h f.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem RegularPull.toAlgHom_apply (h : RegularPull A B p) (f : B) (x : X) :
    (h.toAlgHom f).val x = f.val (p x) := rfl

theorem restrict_regular (s : Y → ι → K) (p : X → Y) :
    RegularPull (symbols (fun x ↦ s (p x))) (symbols s) p :=
  RegularPull.symbols_of (symbol_mem _)

theorem restrict_surjective (s : Y → ι → K) (p : X → Y) :
    Function.Surjective (restrict_regular s p).toAlgHom := by
  intro f
  obtain ⟨P,hP⟩ := symbols_iff.mp f.property
  exact ⟨⟨_,substitute_mem (symbol_mem s) P⟩,Subtype.ext (funext hP)⟩

/-- The image must contain every point at which the polynomials
vanishing on it still vanish. This holds for any polynomial zero locus. -/
def ClosedCoordinates (B : CoordAlg K Y) (p : X → Y) : Prop :=
  ∀ y, (∀ f : B, (∀ x, f.val (p x) = 0) → f.val y = 0) → y ∈ Set.range p

theorem AllPoints.restrict (h : AllPoints (symbols s)) (hc : ClosedCoordinates (symbols s) p) :
    AllPoints (symbols (fun x ↦ s (p x))) := by
  intro φ
  let j := (restrict_regular s p).toAlgHom
  obtain ⟨y,hy⟩ := h (φ.comp j)
  have hz (f : symbols s) (hf : ∀ x, f.val (p x) = 0) : f.val y = 0 := by
    have he : j f = 0 := Subtype.ext (funext hf)
    exact (DFunLike.congr_fun hy f).trans
      ((congrArg φ he).trans (map_zero φ))
  obtain ⟨x,rfl⟩ := hc y hz
  refine ⟨x,AlgHom.ext fun f ↦ ?_⟩
  obtain ⟨f,rfl⟩ := restrict_surjective s p f
  exact DFunLike.congr_fun hy f

theorem Separates.restrict (h : Separates (symbols s)) (hi : Function.Injective p) :
    Separates (symbols (fun x ↦ s (p x))) := by
  intro x y he
  exact hi (h (AlgHom.ext (fun f ↦ DFunLike.congr_fun he ((restrict_regular s p).toAlgHom f))))

end BMSZ.Homogeneous
