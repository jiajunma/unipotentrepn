import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeMultiplier
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Weak integration of finite matrix families -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
open Module
open scoped Classical

variable {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

open MeasureTheory

variable {X E : Type} [MeasurableSpace X] {μ : Measure X}
    [AddCommGroup E] [Module ℂ E]

/-- Only scalar integrals enter. No choice of norm on the range spaces
is needed. -/
def WeakSum (μ : Measure X) (p : X → E) (b : E) : Prop :=
  ∀ L : E →ₗ[ℂ] ℂ, Integrable (fun x ↦ L (p x)) μ ∧
    (∫ x, L (p x) ∂μ) = L b

theorem WeakSum.mem {p : X → E} {b : E} (h : WeakSum μ p b)
    (M : Submodule ℂ E) (hm : ∀ x, p x ∈ M) : b ∈ M := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff M b).mp
  intro L hL
  have he (x) : L (p x) = 0 := ((M.mem_dualAnnihilator L).mp hL) _ (hm x)
  rw [← (h L).2]
  simp only [he,integral_zero]

theorem WeakSum.endomorphism [FiniteDimensional ℂ E] {p : X → Module.End ℂ E}
    {b : Module.End ℂ E} (h : ∀ v, WeakSum μ (fun x ↦ p x v) (b v)) :
    WeakSum μ p b := by
  intro L
  let B := finBasis ℂ E
  let F i := L.comp (LinearMap.smulRightₗ (B.coord i))
  have he (a : Module.End ℂ E) : L a = ∑ i, F i (a (B i)) := by
    have e : a = ∑ i, LinearMap.smulRightₗ (B.coord i) (a (B i)) := by
      ext v
      rw [LinearMap.sum_apply]
      change a v = ∑ i, B.repr v i • a (B i)
      simp only [← map_smul,← map_sum,B.sum_repr]
    conv => lhs; rw [e,map_sum]
    rfl
  simp only [he]
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun x ↦ F i (p x (B i))) μ :=
    (h (B i) (F i)).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ ↦ (h (B i) (F i)).2

theorem WeakSum.blocks [Fintype ι] {p : X → Blocks V} {b : Blocks V}
    (h : ∀ i, WeakSum μ (fun x ↦ p x i) (b i)) : WeakSum μ p b := by
  intro L
  let F i := L.comp (LinearMap.single ℂ (fun j ↦ Module.End ℂ (V j)) i)
  have he (a : Blocks V) : L a = ∑ i, F i (a i) := by
    conv => lhs; rw [← Finset.univ_sum_single a,map_sum]
    rfl
  simp only [he]
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun x ↦ F i (p x i)) μ :=
    (h i (F i)).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ ↦ (h i (F i)).2

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
