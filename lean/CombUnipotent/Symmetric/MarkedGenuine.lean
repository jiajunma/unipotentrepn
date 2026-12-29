import CombUnipotent.Symmetric.MarkedDescent

/-! # Genuine families on the determinant cover satisfy both equations of Definition 4.2 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Det

variable {n : ℕ}

structure Genuine (x : Marked n) (w : Fin n → ℤ) where
  atWeight : (Fin n → ℤ) → (x.detCover →* ℂ)
  genuine (ν : Fin n → ℤ) : atWeight ν (deck x) = -1
  translated (ν β : Fin n → ℤ) :
    atWeight (ν + β) = atWeight ν * (x.latticeChar true β).comp (project x)
  differential (ν : Fin n → ℤ) : HasLiftWeight (atWeight ν) (translateWeight w ν)

variable {x : Marked n} {w : Fin n → ℤ}

@[ext] theorem Genuine.ext {γ δ : x.Genuine w} (he : ∀ ν, γ.atWeight ν = δ.atWeight ν) :
    γ = δ := by
  have h := funext he
  cases γ
  cases δ
  cases h
  rfl

theorem translate_sub_one (w ν : Fin n → ℤ) :
    translateWeight (w - 1) ν = translateWeight w ν - 1 := by
  unfold translateWeight
  abel

def inflate (w : Fin n → ℤ) (γ : x.Ordinary true (w - 1)) : x.Genuine w where
  atWeight ν := twist (γ.atWeight ν)
  genuine ν := twist_deck _
  translated ν β := by rw [γ.translated, twist_mul]
  differential ν := by
    rw [twist_weight_iff, ← translate_sub_one]
    exact γ.differential ν

def deflate (γ : x.Genuine w) : x.Ordinary true (w - 1) where
  atWeight ν := descend (γ.genuine ν)
  translated ν β := by
    apply twist_injective
    rw [twist_mul, twist_descend, twist_descend, γ.translated]
  differential ν := by
    rw [translate_sub_one]
    exact descend_weight (γ.genuine ν) (γ.differential ν)

/-- Remove the same phase at every weight. This equivalence also holds
when the displayed weight violates a circle condition. -/
def genuineEquiv (x : Marked n) (w : Fin n → ℤ) :
    x.Genuine w ≃ x.Ordinary true (w - 1) where
  toFun := deflate
  invFun := inflate w
  left_inv γ := Genuine.ext fun ν ↦ twist_descend (γ.genuine ν)
  right_inv γ := Ordinary.ext fun ν z ↦ DFunLike.congr_fun
    (twist_injective (twist_descend (twist_deck (γ.atWeight ν)))) z

theorem genuine_iff (x : Marked n) (w : Fin n → ℤ) :
    Nonempty (x.Genuine w) ↔ x.circleTest true (w - 1) :=
  (x.genuineEquiv w).nonempty_congr.trans (x.ordinary_iff _ _)

theorem inflate_apply (w : Fin n → ℤ) (γ : x.Ordinary true (w - 1))
    (ν : Fin n → ℤ) (g : x.detCover) :
    (inflate w γ).atWeight ν g = phase x g * γ.atWeight ν (project x g) := rfl

theorem deflate_apply (γ : x.Genuine w) (ν : Fin n → ℤ) (g : x.detCover) :
    (deflate γ).atWeight ν (project x g) = γ.atWeight ν g / phase x g :=
  descend_project (γ.genuine ν) g

end BMSZ.Counting.Symmetric.Marked
