import CombUnipotent.Analysis.IntegralThetaIdeal
import Mathlib.RingTheory.Nullstellensatz

/-! # Explicit quadratic pullback over the finite-dimensional joint space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module BMSZ.Orbit MvPolynomial

variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Fintype ι]
  (a : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (b : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))

def quadratic (u : Coordinate V) : MvPolynomial ι ℂ :=
  ∑ i, ∑ j, X i * (X j * C (u ((b (Pi.basisFun ℂ ι i)).comp (a (Pi.basisFun ℂ ι j)))))

theorem quadratic_eval (u : Coordinate V) (z : ι → ℂ) :
    aeval z (quadratic a b u) = u ((b z).comp (a z)) := by
  let w := Pi.basisFun ℂ ι
  have he : (∑ i, z i • w i) = z := by
    simpa only [w,Pi.basisFun_repr] using w.sum_repr z
  calc
    _ = ∑ i, ∑ j, z i * (z j * u ((b (w i)).comp (a (w j)))) := by
      simp [quadratic,w]
    _ = u (LinearMap.llcomp ℂ V W V (b (∑ i, z i • w i)) (a (∑ j, z j • w j))) := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        Finset.smul_sum,smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact mul_left_comm _ _ _
    _ = _ := by rw [he]; rfl

def pullback : Poly V →+* MvPolynomial ι ℂ :=
  (MvPolynomial.aeval (quadratic a b)).toRingHom

theorem pullback_eval (p : Poly V) (z : ι → ℂ) :
    aeval z (pullback a b p) = ev ((b z).comp (a z)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [pullback,ev]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p u hp =>
    rw [map_mul,map_mul,hp,map_mul]
    simp [pullback,ev,quadratic_eval]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {D : Set (Module.End ℂ V)} {T : Set (Module.End ℂ W)} {xs : DualPart}

/-- The needed inclusion in Lemma 8.7 followed by the Nullstellensatz.
The maps may be any pair of linear families of rectangular matrices. -/
theorem regular_radical (D : Set (Module.End ℂ V))
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hd : xs.sum = finrank ℂ W)
    (ht : ∀ z, (a z).comp (b z) ∈ T) :
    (rankIdeal T xs).map (pullback b a) ≤
      ((rankIdeal D (DualPart.momentDescent xs (finrank ℂ V))).map (pullback a b)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),Ideal.map_le_iff_le_comap]
  intro g hg
  apply Ideal.mem_comap.mpr
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  rw [pullback_eval]
  apply moment_vanish (D := D) (a z) (b z) h hd (ht z) _ g hg
  intro f hf
  rw [← pullback_eval]
  exact mem_zeroLocus_iff.mp hz _ (Ideal.mem_map_of_mem _ hf)

end BMSZ.Analysis.SectionTen.Moment
