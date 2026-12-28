import CombUnipotent.Theory.MixedBoundRegular

/-! # Growth of concrete finite-dimensional subspaces in a quotient algebra -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Module Submodule

variable {R : Type} [Ring R] [Algebra ℂ R] {I J : TwoSidedIdeal R}
  {V W : Submodule ℂ R} {n d : ℕ}


abbrev space (I : TwoSidedIdeal R) : Submodule ℂ R :=
  Submodule.restrictScalars ℂ I.asIdeal

def image (I : TwoSidedIdeal R) (V : Submodule ℂ R) (n : ℕ) :=
  (V^n).map (space I).mkQ

def size (I : TwoSidedIdeal R) (V : Submodule ℂ R) (n : ℕ) :=
  finrank ℂ (image I V n)

/-- An integral growth bound for the quotient, tested on every
finite-dimensional subspace containing the identity. -/
def Growth (I : TwoSidedIdeal R) (d : ℕ) : Prop :=
  ∀ V : Submodule ℂ R, V.FG → 1 ≤ V → ∃ C : ℕ, ∀ n, size I V n ≤ C * (n+1)^d

theorem finite (I : TwoSidedIdeal R) (hv : V.FG) (n : ℕ) :
    FiniteDimensional ℂ (image I V n) :=
  Module.Finite.of_fg ((hv.pow n).map _)

theorem increases (I : TwoSidedIdeal R) (hv : V.FG) (h₁ : 1 ≤ V) :
    Monotone (size I V) := by
  intro i j h
  have := finite I hv j
  apply Submodule.finrank_mono
  exact Submodule.map_mono (pow_le_pow_right₀ h₁ h)

theorem enlarge (I : TwoSidedIdeal R) (hw : W.FG) (h : V ≤ W) (n : ℕ) :
    size I V n ≤ size I W n := by
  have := finite I hw n
  apply Submodule.finrank_mono
  exact Submodule.map_mono (pow_le_pow_left₀ (bot_le : (⊥ : Submodule ℂ R) ≤ V) h n)

theorem factor_map (h : I ≤ J) (V : Submodule ℂ R) (n : ℕ) :
    (image I V n).map (Submodule.factor (show space I ≤ space J from h)) = image J V n := by
  rw [image,image,← Submodule.map_comp]
  rfl

theorem Growth.quotient (hg : Growth I d) (h : I ≤ J) : Growth J d := by
  intro V hv h₁
  obtain ⟨C,hC⟩ := hg V hv h₁
  refine ⟨C,fun n ↦ le_trans ?_ (hC n)⟩
  have := finite I hv n
  rw [size,← factor_map h]
  exact Submodule.finrank_map_le _ _

end BMSZ.Theory.MixedBound
