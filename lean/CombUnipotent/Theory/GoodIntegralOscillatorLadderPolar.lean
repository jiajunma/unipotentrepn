import CombUnipotent.Theory.GoodIntegralOscillatorLadderColumn

/-! # The two polar factors on the real position space -/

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

def basis (d : ClassicalGroup.Diagram S A U R l m n) (k : K n) :=
  SiegelDistribution.rotate d.D₀.basis k

include a

theorem row_matrix (g : S.G) (x : coord n) :
    row n (matrix a g x) =
      (basis d k).act (Symplectic.pair d.D₀.howe 1 (rep S g⁻¹)) (row n x) := by
  apply (basis d k).injective
  rw [Adapted.act_vec]
  ext y
  exact inverse_column a g x y

theorem source_compact (g : S.G) (hg : (rep S g⁻¹).val ∈ S.space.compactGroup)
    (v w : coord n) : dot (matrix a g v) (matrix a g w) = dot v w := by
  rw [← row_dot,← row_dot v w,row_matrix,row_matrix]
  let b := Symplectic.pair d.D₀.howe 1 (rep S g⁻¹)
  have hb : b.val ∈ (R.space.howeSpace S.space d.D₀.howe).compactGroup :=
    R.space.howeAction_mem_compactGroup S.space d.D₀.howe
      (a := (1 : R.space.realGroup).val) (b := (rep S g⁻¹).val)
      R.space.compactGroup.one_mem hg
  exact (basis d k).inner_preserved b hb (row n v) (row n w)

variable {q : ℕ} {g : S.G}
  (B : PositiveDiagonal (rep S g⁻¹) q)
  (hi : S.space.inverter * rep S g⁻¹ * S.space.inverter⁻¹ = (rep S g⁻¹)⁻¹)

include B hi

theorem source_self (v w : coord n) :
    dot v (matrix a g w) = dot (matrix a g v) w := by
  rw [← row_dot,← row_dot (matrix a g v) w,row_matrix,row_matrix]
  exact ((Symplectic.Axis.right_polar (basis d k) B hi).symmetric _ _).symm

theorem source_eigen (x : coord n) (hx : x ≠ 0) (t : ℝ) (he : matrix a g x = t • x) :
    0 < t := by
  have hr : row n x ≠ 0 := by
    intro h
    apply hx
    change (CompactFrame.read n (row n x)).1 = 0
    rw [h,map_zero]
    rfl
  refine (Symplectic.Axis.right_polar (basis d k) B hi).positive (row n x) hr t ?_
  rw [← row_matrix a,he,map_smul]

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
