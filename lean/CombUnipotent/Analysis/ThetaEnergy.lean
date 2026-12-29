import CombUnipotent.Analysis.ThetaCompactAction
import CombUnipotent.Analysis.PositiveForm
import CombUnipotent.Analysis.QuotientDualReproduce

/-!
# Haar energy on an algebraic compact representation

A different coefficient functional may be chosen for each nonzero
vector. This avoids a choice of Hilbert globalization on any subquotient.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap OpenCell.Compact MeasureTheory BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {K X I : Type} [Group K] [TopologicalSpace K] [AddCommGroup X] [Module ℂ X]
  {r : K →* Module.End ℂ X} {Q : Form X}

structure InvariantEnergy (r : K →* Module.End ℂ X) (Q : Form X) : Prop where
  sign : ∀ x, Nonnegative (Q x x)
  unitary : ∀ k x y, Q (r k x) (r k y) = Q x y

section Haar

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]

include dk in
theorem energy_exists (hc : weakContinuous r) {x : X} (hx : x ≠ 0) :
    ∃ Q : Form X, InvariantEnergy r Q ∧ 0 < (Q x x).re := by
  obtain ⟨L,hL⟩ : ∃ L : Dual ℂ X, L x ≠ 0 := by
    by_contra! h
    exact hx (Submodule.mem_bot ℂ |>.mp
      ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun L _ ↦ h L))
  have hi (u v : X) : Integrable (fun k ↦ conj (L (r k u)) * L (r k v)) dk :=
    ((hc u L).star.mul (hc v L)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let Q : Form X := {
    toFun u := {
      toFun v := ∫ k, conj (L (r k u)) * L (r k v) ∂dk
      map_add' v w := by
        simp only [map_add,mul_add,integral_add (hi u v) (hi u w)]
      map_smul' c v := by
        simp only [map_smul,smul_eq_mul,RingHom.id_apply,mul_left_comm _ c,integral_const_mul] }
    map_add' u v := by
      ext w
      simp only [LinearMap.coe_mk,AddHom.coe_mk,map_add,add_mul,integral_add (hi u w) (hi v w),
        LinearMap.add_apply]
    map_smul' c u := by
      ext w
      simp only [LinearMap.coe_mk,AddHom.coe_mk,map_smul,smul_eq_mul,map_mul,mul_assoc,
        integral_const_mul,LinearMap.smul_apply] }
  have he (u : X) : Q u u = ((∫ k, ‖L (r k u)‖ ^ 2 ∂dk : ℝ) : ℂ) := by
    change (∫ k, conj (L (r k u)) * L (r k u) ∂dk) = _
    simp_rw [Complex.conj_mul',← Complex.ofReal_pow,integral_complex_ofReal]
  refine ⟨Q,⟨fun u ↦ ?_,fun k u v ↦ ?_⟩,?_⟩
  · rw [he]
    exact ⟨integral_nonneg (fun _ ↦ sq_nonneg _),rfl⟩
  · have e := integral_mul_right_eq_self (fun g ↦ conj (L (r g u)) * L (r g v)) k (μ := dk)
    simp only [map_mul] at e
    exact e
  rw [he, Complex.ofReal_re]
  exact ((hc x L).norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := dk) (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (x := 1)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (by simpa using hL)))

end Haar

namespace InvariantEnergy

variable (h : InvariantEnergy r Q) {p : ℝ → K} {A : Module.End ℂ X}

include h

theorem skew (hp : Direction p) (hd : velocity r p A) (x y : X) :
    Q (A x) y = -Q x (A y) := by
  have eq (t : ℝ) : conj (Q y (r (p t) x)) = Q x (r (p (-t)) y) := by
    rw [hermitian h.sign,← h.unitary (p t) x (r (p (-t)) y)]
    have e : r (p t) (r (p (-t)) y) = y := by
      change (r (p t) * r (p (-t))) y = y
      rw [← map_mul,← hp.add,add_neg_cancel,hp.zero,map_one]
      rfl
    rw [e]
  have he := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hd x (Q y))
  change HasDerivAt (fun t ↦ conj (Q y (r (p t) x))) (conj (Q y (A x))) 0 at he
  simp only [eq,hermitian h.sign] at he
  have hm := hd.scaled (-1) y (Q x)
  simp only [neg_one_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,
    LinearMap.neg_apply,map_neg] at hm
  exact he.unique hm

variable [Fintype I] {line : I → ℝ → K} {b : I → Module.End ℂ X}

theorem sum (hp : ∀ i, Direction (line i)) (hd : ∀ i, velocity r (line i) (b i))
    {z : ℂ} {x : X} (hx : laplace b x = z • x) :
    ∑ i, (Q (b i x) (b i x)).re = z.re * (Q x x).re := by
  have he := congrArg (Q x) hx
  simp only [laplace_apply,map_neg,map_sum,map_smul,smul_eq_mul,← Finset.sum_neg_distrib,
    ← h.skew (hp _) (hd _)] at he
  simpa only [Complex.re_sum,Complex.mul_re,(h.sign x).2,mul_zero,sub_zero]
    using congrArg Complex.re he

omit [TopologicalSpace K] in
theorem norm_bound (x y : X) : ‖Q x y‖ ^ 2 ≤ (Q x x).re * (Q y y).re := by
  have e := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) (c := preInner h.sign) x y
  change ‖Q x y‖ * ‖Q y x‖ ≤ _ at e
  rw [← hermitian h.sign y x,RCLike.norm_conj] at e
  rw [sq]
  exact e

end InvariantEnergy

theorem compact_positive [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
    [dk.IsOpenPosMeasure] [Fintype I] {line : I → ℝ → K} {b : I → Module.End ℂ X}
    (hc : weakContinuous r) (hp : ∀ i, Direction (line i))
    (hd : ∀ i, velocity r (line i) (b i)) (z : ℂ) (hz : (laplace b).HasEigenvalue z) :
    0 ≤ z.re := by
  obtain ⟨x,hx,hn⟩ := hz.exists_hasEigenvector
  obtain ⟨Q,h,hpQ⟩ := energy_exists dk hc hn
  apply nonneg_of_mul_nonneg_left _ hpQ
  rw [← h.sum hp hd (Module.End.mem_eigenspace_iff.mp hx)]
  exact Finset.sum_nonneg (fun _ _ ↦ (h.sign _).1)

end BMSZ.Analysis.SectionTen.HarishChandra
