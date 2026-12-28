import CombUnipotent.Theory.GoodIntegralSuccessive
import CombUnipotent.Theory.GoodAbsoluteUniform

/-! # A radial bound propagated along every row of the tower -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

/-- A positive radial envelope of order μ. Its continuity is used
when applying the next Haar estimate and on compact sets. -/
structure Radial (S : Stage) (μ : ℝ) where
  val : Coord S.sig.rank → ℝ
  cont : Continuous val
  pos : ∀ t, 0 < val t
  growth : IsBounded S.sig.kind.mult μ S.native.profile val

variable {A S : Stage} {μ ν e θ : ℝ} {x : ℕ}

def Radial.onGroup (U : Radial A μ) (g : A.G) := U.val (A.native.coord g)

theorem Radial.continuous (U : Radial A μ) : Continuous U.onGroup :=
  U.cont.comp A.continuous

theorem Radial.decrease (U : Radial A μ) (h : ν ≤ μ ∨ A.sig.rank = 0) :
    IsBounded A.sig.kind.mult ν A.native.profile U.val := by
  have I := fun t ↦ isBounded_iff (μ := t) (Data.mult_pos A.sig.kind).le
    (F := U.val) A.native.hc
  obtain ⟨c,n,hc,u⟩ := (I μ).mp U.growth
  refine (I ν).mpr ⟨c,n,hc,fun t ↦ (u t).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (mul_nonneg hc.le (poly_nonneg _ _))
  unfold Analysis.growth
  rcases h with h|h
  · exact sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left h
        (neg_nonpos.mpr (div_nonneg (Data.mult_pos _).le (by norm_num)))) (mass_nonneg t)) le_rfl
  have : IsEmpty (Fin A.sig.rank) := by rw [h]; infer_instance
  simp [mass]

/-- Pay for an exponential moment in the order parameter. -/
def Radial.weight (U : Radial A μ) (θ : ℝ) : Radial A (μ - θ) where
  val t := Real.exp (A.sig.kind.alpha * θ * mass t) * U.val t
  cont := by
    have := U.cont
    unfold mass
    fun_prop
  pos t := mul_pos (Real.exp_pos _) (U.pos t)
  growth := by
    have hc := (Data.mult_pos A.sig.kind).le
    obtain ⟨c,n,hp,u⟩ := (isBounded_iff hc A.native.hc).mp U.growth
    refine (isBounded_iff hc A.native.hc).mpr ⟨c,n,hp,fun t ↦ ?_⟩
    refine (mul_le_mul_of_nonneg_left (u t) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    unfold Analysis.growth Kind.alpha
    ring

def Radial.scale (U : Radial A μ) (c : ℝ) (h : 0 < c) : Radial A μ where
  val t := c * U.val t
  cont := continuous_const.mul U.cont
  pos t := mul_pos h (U.pos t)
  growth := by
    obtain ⟨a,n,ha,g⟩ := U.growth
    refine ⟨c * a,n,mul_pos h ha,fun t ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_left (g t) h.le).trans_eq (by simp only [mul_assoc])

theorem step_order (d : Successor S A x) (U : Radial A (A.order - e)) :
    ∃ μ, IsBounded A.sig.kind.mult μ A.native.profile U.val ∧
      S.sig.kind.delta - e ≤ first S.sig A.sig μ := by
  cases h : A.rows with
  | nil =>
    obtain ⟨hr,hf⟩ := GoodAbsolute.last d h
    refine ⟨A.order + S.sig.kind.delta - e,U.decrease (.inr hr),?_⟩
    unfold ActualMargins.first at *
    linarith
  | cons y ys =>
    refine ⟨_,U.growth,?_⟩
    have hh := GoodAbsolute.margin d h
    have hr := S.sorted
    rw [d.rows,h,List.pairwise_cons] at hr
    have hy : (y : ℝ) ≤ x := by exact_mod_cast hr.1 _ List.mem_cons_self
    unfold ActualMargins.first at *
    linarith

end BMSZ.Theory.GoodIntegral.TowerBounds
