import CombUnipotent.Theory.FineExteriorFrobenius
import CombUnipotent.Theory.GeneralLinearUnitaryModels

/-! # Normalized scalar sections supply the compact Frobenius picture -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open GLUnitary (FromCharacter line)
open GoodUnitary (FromTrivial)

variable {H K G : Type} [Group H] [Group K] [Group G] [TopologicalSpace H]
    [CompactSpace H] [TopologicalSpace K] [TopologicalSpace G]
    {Q : Subgroup G} {φ : Q →* ℂ} {X : Action G}

/-- A positive continuous modulus on a compact group is trivial. -/
theorem modulus (δ : H →* ℝ) (hp : ∀ h, 0 < δ h) (hc : Continuous δ) (h : H) :
    δ h = 1 := by
  obtain ⟨B,hB⟩ := (isCompact_univ.image hc).bddAbove
  have le (g : H) : δ g ≤ 1 := by
    by_contra! hg
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B hg
    rw [← map_pow] at hn
    exact (not_lt_of_ge (hB ⟨g ^ n,Set.mem_univ _,rfl⟩)) hn
  apply le_antisymm (le h)
  calc
    1 = δ h * δ h⁻¹ := by rw [← map_mul,mul_inv_cancel,map_one]
    _ ≤ δ h * 1 := mul_le_mul_of_nonneg_left (le _) (hp h).le
    _ = δ h := mul_one _

/-- The smooth extension property in the normalized section model.
It is only needed for continuous functions with finite right orbit span. -/
def Extends (M : FromCharacter Q φ X) (i : K →* G) (r : H →* K) (η : H → ℂ) : Prop :=
  ∀ f : K → ℂ, Continuous f → RightFinite f → (∀ h x, f (r h*x) = η h * f x) →
    ∃ v, ∀ k, M.sections.realize v (i k) = f k

/-- The only fullness input is extension. Separation follows from the
parabolic decomposition, covariance from normalization and compactness. -/
def normalized (M : FromCharacter Q φ X) {i : K →* G} {r : H →* K} {η : H → ℂ}
    (onto : ∀ x : M.K, ∃ k, i k = x.val)
    (q : H →* Q) (agree : ∀ h, (q h : G) = i (r h))
    (hc : Continuous (M.split.δ.comp q)) (he : ∀ h, φ (q h) = η h)
    (ext : Extends M i r η) : Picture i r η X where
  eval k := ((ContinuousMap.evalCLM ℂ (i k)).comp M.sections.realize).toLinearMap
  separates := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply M.sections.separates
    intro k
    obtain ⟨x,hx⟩ := onto k
    rw [map_sub,sub_apply,sub_eq_zero,← hx]
    exact hvw x
  translate k x v := by
    change M.sections.realize (X.act (i k) v) (i x) = M.sections.realize v (i (x*k))
    rw [M.sections.translate,map_mul i]
  covariant h x v := by
    have hm : M.split.δ (q h) = 1 :=
      modulus _ (fun g ↦ M.split.positive (q g)) hc h
    change M.sections.realize v (i (r h*x)) = η h • M.sections.realize v (i x)
    rw [map_mul i,← agree,M.formula,hm,Real.sqrt_one,Complex.ofReal_one,one_mul,he]
  extend := ext

/-- The standard smooth model with a trivial inducing line is a special
case of the scalar model. -/
def trivialSections (M : FromTrivial Q X) : FromCharacter Q 1 X where
  K := M.K
  dk := M.dk
  split := M.split
  sections := {
    realize := M.sections.realize
    faithful := M.sections.faithful
    levi := id
    covariance := by
      intro q a x
      refine (M.sections.covariance q a x).trans ?_
      change (Real.sqrt (M.split.δ q) : ℂ) • M.sections.realize x a =
        (Real.sqrt (M.split.δ q) : ℂ) • ((1 : ℂ) • M.sections.realize x a)
      rw [one_smul]
    translate := M.sections.translate }
  identity := rfl

end BMSZ.Theory.FineExterior
