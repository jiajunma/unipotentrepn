import CombUnipotent.Symmetric.MarkedChartEquations

/-! # Character equations in the physical order of the eigenlines -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan

variable {n : ℕ} (x : Marked n) (u : Bool) (w : Fin n → ℤ)

def OrdinaryGrid (γ : (Fin n → ℤ) → x.torus u →* ℂ) : Prop :=
  (∀ μ b, γ (μ + b) = γ μ * x.latticeChar u b) ∧
  ∀ μ, HasWeight (γ μ) (translateWeight w μ)

def CoverGrid (γ : (Fin n → ℤ) → x.detCover →* ℂ) : Prop :=
  (∀ μ b, γ (μ + b) = γ μ * (x.latticeChar true b).comp (Det.project x)) ∧
  (∀ μ, Det.HasLiftWeight (γ μ) (translateWeight w μ)) ∧
  ∀ μ, γ μ (Det.deck x) = -1

def ordinaryGridEquiv : {γ // OrdinaryGrid x u w γ} ≃ x.Ordinary u w where
  toFun γ := ⟨γ.val, γ.property.1, γ.property.2⟩
  invFun γ := ⟨γ.atWeight, γ.translated, γ.differential⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Ordinary.ext fun _ _ ↦ rfl

def coverGridEquiv : {γ // CoverGrid x w γ} ≃ x.Genuine w where
  toFun γ := ⟨γ.val, γ.property.2.2, γ.property.1, γ.property.2.1⟩
  invFun γ := ⟨γ.atWeight, γ.translated, γ.differential, γ.genuine⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Genuine.ext fun _ ↦ rfl

end BMSZ.Counting.Symmetric.Marked.Cartan
