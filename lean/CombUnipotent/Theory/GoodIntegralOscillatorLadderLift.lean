import CombUnipotent.Theory.GoodIntegralOscillatorLadderIsometry

/-! # Lifting the radial motion and transferring it to position coordinates -/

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


namespace Orbital
open Ladder
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {k : K n} {r κ : ℕ}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

variable {q : ℕ} {g : S.G} (B : PositiveDiagonal (rep S g⁻¹) q)

theorem lift (hp : S.CoverData) (B : PositiveDiagonal (rep S g⁻¹) q) :
    ∃ z : ℝ → S.G, Continuous z ∧ z 0 = 1 ∧
      ∀ s, rep S (z s)⁻¹ = Radial.element B s := by
  let b (s : ℝ) : S.H := S.matrix.rep.symm (Radial.element B s)
  have he (s) : S.matrix.rep (b s) = Radial.element B s := S.matrix.rep.apply_symm_apply _
  have hc : Continuous b := by
    apply S.matrix.path
    intro x f
    simp only [he]
    exact Radial.entries B x f
  have hz : b 0 = 1 := by simp only [b,Radial.element_zero,map_one]
  have hm (s r) : b (s+r) = b s * b r := by
    simp only [b,Radial.element_add,map_mul]
  obtain ⟨γ,h0,_,hγ,hp⟩ := S.native.cover.lift_line hp.finite b hc hz hm
  refine ⟨fun s ↦ (γ s)⁻¹,hγ.inv,by simp only [h0,inv_one],fun s ↦ ?_⟩
  rw [inv_inv]
  change S.matrix.rep (S.native.cover.proj (γ s)) = _
  rw [hp,he]

include a B

theorem transfer {x : coord n} {u : ℝ} (hx : matrix a g x = u • x)
    {z : S.G} {s : ℝ} (hz : rep S z⁻¹ = Radial.element B s) :
    matrix a z x = weight s u • x := by
  apply column_injective (d := d) (k := k)
  ext y
  rw [inverse_column a,hz,map_smul]
  change Radial.value B s (column d k x y) = weight s u • column d k x y
  rw [← Complex.coe_smul]
  refine Radial.scalar B s ?_
  rw [← inverse_column a,hx,map_smul,Complex.coe_smul]
  rfl

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
