import CombUnipotent.Theory.GoodIntegralOscillatorOrdinary
import CombUnipotent.Theory.GoodIntegralOscillatorChoice

/-! # Independence of the normalized model in ordinary Howe finiteness -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace OrdinaryTransfer
variable {S R : ClassicalGroup} {n m : ℕ} {Ω : Oscillator (R.G × S.G) n}
  {Ψ : Oscillator (R.G × S.G) m}
  (T : Model n ≃L[ℂ] Model m)
  (h : ∀ g x, T ((Ω.atPoint g).op x) = (Ψ.atPoint g).op (T x))

def preimage (U : Invariant (residual Ψ)) : Invariant (residual Ω) :=
  ⟨U.val.comap (descend T h).toLinearMap,U.prop.1.preimage (descend T h).continuous,by
    intro g x hx
    change descend T h (residual Ω g x) ∈ U.val
    rw [intertwines]
    exact U.prop.2 g _ hx⟩

theorem cancel (U : Invariant (residual Ω)) :
    preimage T h (preimage T.symm (symm T h) U) = U := by
  apply Subtype.ext
  ext x
  change descend T.symm (symm T h) (descend T h x) ∈ U.val ↔ x ∈ U.val
  rw [leftInverse T h x]

def order : Invariant (residual Ψ) ≃o Invariant (residual Ω) where
  toFun := preimage T h
  invFun := preimage T.symm (symm T h)
  left_inv := cancel T.symm (symm T h)
  right_inv := cancel T h
  map_rel_iff' := by
    intro U V
    constructor
    · intro hv y hy
      obtain ⟨x,rfl⟩ := surjective T h y
      exact hv (show x ∈ (preimage T h U).val from hy)
    · exact fun hv _ hx ↦ hv hx

theorem maximal {U : Invariant (residual Ψ)}
    (hu : MaximalIn (whole (residual Ψ)) U) :
    MaximalIn (whole (residual Ω)) (order T h U) := by
  let f := order T h
  have ht : f (whole (residual Ψ)) = whole (residual Ω) := Subtype.ext rfl
  refine ⟨ht ▸ f.strictMono hu.1,fun V hv hw ↦ ?_⟩
  obtain ⟨W,rfl⟩ := f.surjective V
  rw [← ht] at hw
  exact congrArg f (hu.2 W (f.le_iff_le.mp hv) (f.lt_iff_lt.mp hw))

def post (U : Submodule ℂ (R.native.K → ℂ)) :
    homSpace R.native.K.subtype (residual Ω) U →ₗ[ℂ]
      homSpace R.native.K.subtype (residual Ψ) U where
  toFun A := ⟨(descend T h).toLinearMap.comp A.val,by
    intro t f g hf
    change descend T h (A.val g) = residual Ψ _ (descend T h (A.val f))
    rw [A.prop t f g hf,intertwines]⟩
  map_add' A B := by
    apply Subtype.ext
    exact LinearMap.ext fun x ↦ map_add (descend T h) (A.val x) (B.val x)
  map_smul' c A := by
    apply Subtype.ext
    exact LinearMap.ext fun x ↦ map_smul (descend T h) c (A.val x)

theorem post_injective (U : Submodule ℂ (R.native.K → ℂ)) :
    Function.Injective (post T h U) := by
  intro A B e
  apply Subtype.ext
  exact LinearMap.ext fun x ↦ (leftInverse T h).injective
    (DFunLike.congr_fun (congrArg Subtype.val e) x)

include h in
theorem transfer (a : FiniteHowe Ω) : FiniteHowe Ψ := by
  refine ⟨(InvImage.wf (order T h) a.length).mono
      (fun _ _ e ↦ (order T h).strictMono e),?_,?_⟩
  · intro U hf hc hs hn hi
    have ha := a.multiplicity U hf hc hs hn hi
    let F := post T.symm (symm T h) U
    have hf : Function.Injective F := post_injective T.symm (symm T h) U
    exact @FiniteDimensional.of_injective ℂ
      (homSpace R.native.K.subtype (residual Ψ) U) _ _ _
      (homSpace R.native.K.subtype (residual Ω) U) _ _ F hf ha
  · intro U V hu hv
    exact (order T h).injective (a.howe _ _ (maximal T h hu) (maximal T h hv))

end OrdinaryTransfer
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
