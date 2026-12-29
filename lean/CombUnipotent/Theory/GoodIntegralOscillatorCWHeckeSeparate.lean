import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeMultiplier

/-! # Independence of distinct nonzero traces on simple matrix blocks -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
open Module
open scoped Classical

variable {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

variable [Fintype ι] [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Nontrivial (V i)]

theorem separate (M : Submodule ℂ (Blocks V)) (h : Cyclic M)
    (hm : ∀ a ∈ M, ∀ b ∈ M, a*b ∈ M)
    (hd : ∀ i j, (∀ a ∈ M, LinearMap.trace ℂ (V i) (a i) =
      LinearMap.trace ℂ (V j) (a j)) → i = j)
    (j : ι) (b : Blocks V) (hb : b ∈ M) :
    ∃ c ∈ M, c j = b j ∧ ∀ i ≠ j, c i = 0 := by
  let : ∀ i, Module (multiplier M) (V i) := coordinate M
  have : ∀ i, IsScalarTower ℂ (multiplier M) (V i) := coordinate_tower M
  have : ∀ i, IsSimpleModule (multiplier M) (V i) :=
    fun i ↦ coordinate_simple M h hm i
  have hs : Distinguished (multiplier M) V :=
    fun i k e ↦ hd i k fun a ha ↦ e ⟨a,hm a ha⟩
  obtain ⟨a,ha,he⟩ := isolate hs j
  refine ⟨a.val*b,a.prop b hb,?_,?_⟩
  · exact LinearMap.ext fun x ↦ ha (b j x)
  exact fun i hi ↦ LinearMap.ext fun x ↦ he i hi (b i x)

theorem trace_relation (M : Submodule ℂ (Blocks V)) (h : Cyclic M)
    (hm : ∀ a ∈ M, ∀ b ∈ M, a*b ∈ M)
    (hd : ∀ i j, (∀ a ∈ M, LinearMap.trace ℂ (V i) (a i) =
      LinearMap.trace ℂ (V j) (a j)) → i = j)
    (hn : ∀ i, ∃ b ∈ M, LinearMap.trace ℂ (V i) (b i) ≠ 0)
    (z : ι → ℂ) (hz : ∀ a ∈ M, ∑ i, z i * LinearMap.trace ℂ (V i) (a i) = 0) :
    ∀ j, z j = 0 := by
  intro j
  obtain ⟨b,hb,hj⟩ := hn j
  obtain ⟨c,hc,he,ho⟩ := separate M h hm hd j b hb
  have H := hz c hc
  rw [Finset.sum_eq_single j] at H
  · rw [he] at H
    exact (mul_eq_zero.mp H).resolve_right hj
  · intro i _ hi
    rw [ho i hi,map_zero,mul_zero]
  simp

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
