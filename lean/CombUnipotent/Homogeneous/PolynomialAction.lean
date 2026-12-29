import CombUnipotent.Homogeneous.TranslateSpan

/-! # Polynomial matrix coefficients of the translation representation -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Coordinatewise regularity, independent of a basis. -/
def PolynomialAction (B : CoordAlg K G) (ρ : G →* Module.End K V) : Prop :=
  ∀ (v : V) (l : Module.Dual K V), (fun g ↦ l (ρ g v)) ∈ B

def translateAction (p : G → K) : G →* Module.End K (translateSpan p) where
  toFun g := {
    toFun := fun v ↦ ⟨_,translate_stable v.property g⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  map_one' := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (funext fun x ↦ congrArg v.val (mul_one x))
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (funext fun x ↦ congrArg v.val (mul_assoc x g h).symm)

theorem translate_coefficient (h : GroupCoords B) {p : G → K} (hp : p ∈ B)
    (l : Module.Dual K (G → K)) : (fun g ↦ l (fun x ↦ p (x * g))) ∈ B := by
  obtain ⟨n,a,b,he⟩ := product_split (h.mul hp)
  have e : (fun g ↦ l (fun x ↦ p (x*g))) = ∑ i, l (a i).val • (b i).val := by
    funext g
    have h' : (fun x ↦ p (x*g)) = ∑ i, (b i).val g • (a i).val := by
      funext x
      rw [he x g,Finset.sum_apply]
      exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)
    rw [h',map_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact mul_comm _ _
  rw [e]
  exact B.sum_mem (fun i _ ↦ B.smul_mem (b i).property _)

theorem translate_regular (h : GroupCoords B) {p : G → K} (hp : p ∈ B) :
    PolynomialAction B (translateAction p) := by
  intro v l
  obtain ⟨l',rfl⟩ := LinearMap.exists_extend l
  exact translate_coefficient h (translate_le h hp v.property) l'

end BMSZ.Homogeneous
