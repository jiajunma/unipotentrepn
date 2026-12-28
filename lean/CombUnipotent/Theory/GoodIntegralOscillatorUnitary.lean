import CombUnipotent.Theory.GoodIntegralOscillatorSeparation
import CombUnipotent.Theory.GoodIntegralOscillatorFlag

/-! # Unitarity of the Rallis quotient from a scalar distribution -/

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

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

open Analysis.OpenCell.Compact Analysis.Cutoff
open scoped NNReal ENNReal

attribute [local instance] dk_left dk_inv locally σfinite inv

variable {P : Subgroup R.G} {α : P →* ℂ}

namespace Functional

variable (D : Functional Ω)

def Covariant (α : P →* ℂ) : Prop :=
  ∀ p : P, ∀ v, D.ev ((Symplectic.target Ω).act p.val v) = α p * D.ev v

theorem multiply (hc : D.Covariant α) (x : Space Ω) (p : P) :
    D.value (residual Ω p.val x) = α p * D.value x := by
  obtain ⟨v,rfl⟩ := (relations (Symplectic.source Ω)).mkQ_surjective x
  exact hc p v

theorem translate (hc : D.Covariant α) (x : Space Ω) (g : R.G)
    {p : P} {a b : R.native.K} (h : a.val * g = p.val * b.val) :
    D.view (residual Ω g x) a = α p * D.view x b := by
  rw [apply,apply]
  change D.value ((residual Ω a.val * residual Ω g) x) = _
  rw [← map_mul,h,map_mul]
  exact D.multiply hc _ _

theorem stable (hc : D.Covariant α)
    (hd : ∀ g : R.G, ∃ p : P, ∃ k, g = p.val * R.native.K.subtype k)
    (g : R.G) (x : Space Ω) (hx : D.view x = 0) :
    D.view (residual Ω g x) = 0 := by
  apply ContinuousMap.ext
  intro a
  obtain ⟨p,b,h⟩ := hd (a.val * g)
  rw [D.translate hc x g (p := p) (b := b) h,hx]
  simp

theorem invariant (hα : Flag R α) (hc : D.Covariant α) (g : R.G) (x y : Space Ω) :
    metric R.dk D.view (residual Ω g x) (residual Ω g y) = metric R.dk D.view x y := by
  obtain ⟨b,t,hb⟩ := hα.jacobian g
  rw [formula,formula]
  refine Eq.trans ?_ (Cutoff.pairing_invariant b (fun k ↦ α (t k))
    (fun k ↦ conj (α (t k))) (fun k ↦ (hb k).2)
    (D.view y).continuous.measurable (D.view x).continuous.star.measurable)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k ↦ ?_
  simp only [D.translate hc y g (hb k).1,D.translate hc x g (hb k).1,map_mul,Cutoff.translate]

theorem unitary (hα : Flag R α) (hc : D.Covariant α) (hd : D.Detects) :
    UnitaryForm (fun g ↦ residual Ω g) (metric R.dk D.view) where
  continuous := continuous_metric _ _
  hermitian x y := inner_conj_symm (𝕜 := ℂ) (image R.dk D.view x) (image R.dk D.view y)
  positive := positive _ _ (D.injective hd (D.stable hc hα.decompose))
  invariant := D.invariant hα hc

theorem simple (hα : Flag R α) (hc : D.Covariant α) (hd : D.Detects)
    (hf : ACC (residual Ω)) (hh : Howe (residual Ω)) :
    Positive.Irreducible (trivialFull Ω) :=
  Rallis.simple Ω
    ⟨hf,D.multiplicity (D.injective hd (D.stable hc hα.decompose)),hh⟩
    (D.unitary hα hc hd)

end Functional
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
