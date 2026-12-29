import CombUnipotent.Annihilator.WeightProjection

/-! # Exactness of one weight on an actual layer -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag
variable {ι : Type} {M : Fibre D.U} {b : Basis ι ℂ M.V} {ω : ι → B.Weight}
variable {N : Fibre D.U} {U V : Submodule ℂ M.V}

/-- Restrict an actual layer to the μ-weight vectors that it contains. -/
def layer (μ : B.Weight) (f : Factor M N U V) : (V ⊓ B.spaceAt M μ : Submodule ℂ M.V) →ₗ[ℂ] N.V :=
  f.q.comp (Submodule.inclusion inf_le_left)

theorem layer_range (h : B.EigenBasis (M := M) b ω) (μ : B.Weight) (f : Factor M N U V) :
    (layer μ f).range = B.spaceAt N μ := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩ H
    let v : V := ⟨x.val,x.prop.1⟩
    change N.d (D.gen H.val) (f.q v) = μ H • f.q v
    rw [← f.action,← map_smul]
    exact congrArg f.q (Subtype.ext (x.prop.2 H))
  intro y hy
  obtain ⟨v,rfl⟩ := f.surj y
  obtain ⟨u,hu,hm⟩ := h.project μ v.val
  exact ⟨⟨M.d u v.val,f.stable u v,hm⟩,(f.action u v).trans (hu N (f.q v) hy)⟩

def layer_kernel (μ : B.Weight) (le : U ≤ V) (f : Factor M N U V) :
    (layer μ f).ker ≃ₗ[ℂ] (U ⊓ B.spaceAt M μ : Submodule ℂ M.V) where
  toFun x := ⟨x.val.val,(f.kernel ⟨x.val.val,x.val.prop.1⟩).mp x.prop,x.val.prop.2⟩
  invFun y := ⟨⟨y.val,le y.prop.1,y.prop.2⟩,(f.kernel ⟨y.val,le y.prop.1⟩).mpr y.prop.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem layer_dimension (h : B.EigenBasis (M := M) b ω) (μ : B.Weight)
    (fd : FiniteDimensional ℂ (B.spaceAt M μ)) (le : U ≤ V) (f : Factor M N U V) :
    finrank ℂ (B.spaceAt N μ) + finrank ℂ (U ⊓ B.spaceAt M μ : Submodule ℂ M.V) =
      finrank ℂ (V ⊓ B.spaceAt M μ : Submodule ℂ M.V) := by
  let := Submodule.finiteDimensional_of_le
    (show V ⊓ B.spaceAt M μ ≤ B.spaceAt M μ from inf_le_right)
  have e := (layer μ f).finrank_range_add_finrank_ker
  rwa [layer_range h μ f,(layer_kernel μ le f).finrank_eq] at e

end Flag
end BMSZ.Counting.Continuation.AV

