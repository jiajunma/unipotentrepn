import CombUnipotent.Howe.ModeratePair

/-!
# Powers of the shifted compact Laplacian

For a fixed inner product invariant under the compact group,
one power of the shifted Laplacian controls the original norm
and the norm of any one compact derivative. Commutation then
bounds every word.
-/

noncomputable section
namespace BMSZ.Howe.Prescribed
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Analysis.SectionTen.HarishChandra
open Theta Filter Topology RallisRange.SourceNorms
open scoped Classical InnerProductSpace ComplexConjugate

variable {E I : Type} [AddCommGroup E] [Module ℂ E] [Fintype I]
  {p : Seminorm ℂ E} {K : I → Module.End ℂ E} {J : Form E}
  (hJ : ∀ x, J x x = ↑((p x)^2)) (hs : ∀ i, Moderate.Skew J (K i))

def shift (K : I → Module.End ℂ E) : Module.End ℂ E := 1 + laplace K

theorem shift_apply (K : I → Module.End ℂ E) (x : E) :
    shift K x = x - ∑ i, K i (K i x) := by
  rw [shift,LinearMap.add_apply,one_apply_eq_self,laplace_apply,sub_eq_add_neg]

include hJ hs

theorem energy (x : E) : p x^2 + ∑ i, p (K i x)^2 ≤ p x * p (shift K x) := by
  have e : (J x (shift K x)).re = p x^2 + ∑ i, p (K i x)^2 := by
    rw [shift_apply,map_sub,map_sum,Complex.sub_re,hJ,Complex.ofReal_re,Complex.re_sum]
    simp_rw [fun i ↦ (hs i).energy hJ x,Finset.sum_neg_distrib,sub_neg_eq_add]
  rw [← e]
  exact (Complex.re_le_norm _).trans (HasForm.bounded hJ _ _)

theorem norm_shift (x : E) : p x ≤ p (shift K x) := by
  have h := energy hJ hs x
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (p (K i x)))
  nlinarith [apply_nonneg p (shift K x)]

theorem norm_axis (i : I) (x : E) : p (K i x) ≤ p (shift K x) := by
  have h := energy hJ hs x
  have hn := Finset.single_le_sum (f := fun k ↦ p (K k x)^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_nonneg (p x),apply_nonneg p (shift K x),
    mul_le_mul_of_nonneg_right (norm_shift hJ hs x) (apply_nonneg p (shift K x)),
    apply_nonneg p (K i x)]

theorem monotone (x : E) : Monotone fun n : ℕ ↦ p ((shift K ^ n) x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pow_succ',mul_apply_eq_comp]
  exact norm_shift hJ hs _

theorem word_bound (hc : ∀ i, Commute (shift K) (K i)) (l : List I) (x : E) :
    p (Moderate.run K l x) ≤ p ((shift K ^ l.length) x) := by
  induction l generalizing x with
  | nil => simp only [List.length_nil,pow_zero,Moderate.run,one_apply_eq_self,le_refl]
  | cons i l ih =>
    have e : Commute (shift K) (Moderate.run K l) := by
      clear ih x
      induction l with
      | nil => exact Commute.one_right _
      | cons j l ih => exact (hc j).mul_right ih
    change p (K i (Moderate.run K l x)) ≤ _
    apply (norm_axis hJ hs _ _).trans
    rw [show shift K (Moderate.run K l x) = Moderate.run K l (shift K x) from
      DFunLike.congr_fun e.eq x,List.length_cons,pow_succ,mul_apply_eq_comp]
    exact ih _

end BMSZ.Howe.Prescribed
