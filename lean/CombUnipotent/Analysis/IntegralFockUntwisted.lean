import CombUnipotent.Analysis.IntegralFockPull
import CombUnipotent.Analysis.IntegralPolarTwist

/-! # Source action laws on the oscillator polynomials -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

variable {V W G H ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)

include U

theorem linear (g : G) (c : ℂ) (p : MvPolynomial ι ℂ) : a g (c • p) = c • a g p := by
  obtain ⟨q,_,h⟩ := U.source g
  apply MvPolynomial.funext
  intro z
  rw [h,← C_mul',← C_mul',map_mul,map_mul,eval_C,eval_C,h,mul_left_comm]

theorem add (g : G) (p q : MvPolynomial ι ℂ) : a g (p+q) = a g p + a g q := by
  obtain ⟨r,_,h⟩ := U.source g
  apply MvPolynomial.funext
  intro z
  rw [h,map_add,map_add,h,h,mul_add]

theorem one (hi : LinearMap.ker β = ⊥) (p : MvPolynomial ι ℂ) : a 1 p = p := by
  obtain ⟨q,hq,h⟩ := U.source 1
  apply MvPolynomial.funext
  intro z
  have he : q z = z := by
    apply LinearMap.ker_eq_bot.mp hi
    rw [hq,inv_one,map_one]
    rfl
  rw [h,he,map_one,one_mul]

theorem mul (hi : LinearMap.ker β = ⊥) (g l : G) (p : MvPolynomial ι ℂ) :
    a (g*l) p = a g (a l p) := by
  obtain ⟨q,hq,h⟩ := U.source g
  obtain ⟨r,hr,h'⟩ := U.source l
  obtain ⟨w,hw,h''⟩ := U.source (g*l)
  apply MvPolynomial.funext
  intro z
  have he : w z = r (q z) := by
    apply LinearMap.ker_eq_bot.mp hi
    rw [hw,hr,hq,mul_inv_rev,map_mul]
    ext x
    rfl
  rw [h'',h,h',he,map_mul,mul_assoc]

variable [Fintype ι] [FiniteDimensional ℂ W]

theorem semi (adj : ∀ z, α z = P.bilAdjoint Q (β z))
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (g : G) (p : Poly V) (q : MvPolynomial ι ℂ) :
    a g (p • q) = rename (conjugate (s.rep g⁻¹)) p • a g q := by
  obtain ⟨w,hw,h⟩ := U.source g
  have he (r : Poly V) (z : ι → ℂ) :
      eval z (algebraMap (Poly V) (MvPolynomial ι ℂ) r) = ev (P.momentRight Q (β z)) r := by
    rw [hα,← aeval_eq_eval,pullback_eval,adj]
    rfl
  apply MvPolynomial.funext
  intro z
  rw [h,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,h,he,he,conjugate_eval,hw,
    P.momentRight_howeAction Q P.isometryGroup.one_mem (s.compact _).1,mul_left_comm]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
