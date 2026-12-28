import CombUnipotent.Theory.SiegelRegularTranslations

/-! # The two-sided span of a finite left module has finite dimension -/

noncomputable section

namespace BMSZ.Theory.SiegelRegular
open Module
open scoped Classical

variable {H : Type} [Group H]
  {U V W : Submodule ℂ (H → ℂ)}

theorem test {T : End ℂ (H → ℂ)} (h : ∀ k v, v ∈ U → T (right k v) ∈ W) :
    ∀ v ∈ orbit U, T v ∈ W := by
  suffices orbit U ≤ W.comap T from fun _ hv ↦ this hv
  apply iSup_le
  intro k
  rintro _ ⟨v,hv,rfl⟩
  exact h _ _ hv

namespace Stable
variable (u : Stable U)
include u

theorem both : Both (orbit U) := by
  constructor
  · intro g
    apply test
    intro k v hv
    rw [commute]
    exact translated _ (u _ _ hv)
  intro g
  apply test
  intro k v hv
  have he : right g (right k v) = right (g*k) v := by
    ext a
    simp only [right_apply,mul_assoc]
  rw [he]
  exact translated _ hv

def act (g : H) : End ℂ U := (left g).restrict (u g · ·)

def coefficients : Dual ℂ (End ℂ U) →ₗ[ℂ] (H → ℂ) where
  toFun φ g := φ (u.act g)
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

theorem finite (h : FiniteDimensional ℂ U) : FiniteDimensional ℂ (orbit U) := by
  have he : orbit U ≤ LinearMap.range u.coefficients := by
    apply iSup_le
    intro k
    rintro _ ⟨v,hv,rfl⟩
    let φ : Dual ℂ (End ℂ U) :=
      { toFun := fun T ↦ (T ⟨v,hv⟩).val k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨φ,rfl⟩
  exact Submodule.finiteDimensional_of_le he

end Stable

end BMSZ.Theory.SiegelRegular
