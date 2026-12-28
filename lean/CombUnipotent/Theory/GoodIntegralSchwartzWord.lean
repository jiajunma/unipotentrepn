import CombUnipotent.Theory.GoodIntegralProduct
import CombUnipotent.Theory.GoodIntegralPathLift

/-! # Left words with compact parameters on the Schwartz test space -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type} [TopologicalSpace K] [CompactSpace K]

/-- A product of fixed one-parameter subgroups with linear arguments,
interleaved with continuously varying elements of a compact set.
No faithfulness of a matrix projection of the group is required. -/
inductive Word : (E → K → G) → Prop
  | compact (a : K → G) (ha : Continuous a) : Word (fun _ k ↦ a k)
  | line (d : ℝ → G) (hd : Direction d) (l : E →L[ℝ] ℝ) :
      Word (fun x _ ↦ d (l x))
  | mul {u v : E → K → G} (hu : Word u) (hv : Word v) :
      Word (fun x k ↦ u x k * v x k)

variable {u : E → K → G}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] [CompactSpace K] in
theorem Word.change (h : Word u) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {J : Type} [TopologicalSpace J] (l : A →L[ℝ] E) {p : J → K} (hp : Continuous p) :
    Word (fun x k ↦ u (l x) (p k)) := by
  induction h with
  | compact a ha => exact .compact _ (ha.comp hp)
  | line d hd a => exact .line d hd (a.comp l)
  | mul _ _ i j => exact .mul i j

omit [FiniteDimensional ℝ E] [CompactSpace K] in
theorem Word.continuous (h : Word u) :
    Continuous (fun z : E × K ↦ u z.1 z.2) := by
  induction h with
  | compact _ ha => exact ha.comp continuous_snd
  | line _ hd a => exact hd.cont.comp (a.continuous.comp continuous_fst)
  | mul _ _ i j => exact i.mul j

/-- Weighted sup-norm formulation of the Schwartz condition. In every
finite word of exponential coordinates all orders of the derivatives are
taken in the uniform norm, allowing a compact parameter throughout. -/
def Rapid (r : G → ℝ) (f : G → ℂ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Type) [TopologicalSpace K] [CompactSpace K]
    (u : E → K → G), Word u → ∀ n : ℕ, ∃ v : E → G →ᵇ C(K,ℂ),
      ContDiff ℝ ∞ v ∧ ∀ x g k, v x g k = (r g : ℂ)^n * f (u x k * g)

variable {r : G → ℝ} {f : G → ℂ}

omit [IsTopologicalGroup G] in
theorem Rapid.shift (h : Rapid r f) (a : G) :
    Rapid r (fun g ↦ f (a*g)) := by
  intro E _ _ _ K _ _ u hu n
  obtain ⟨v,hv,he⟩ := h E K _ ((Word.compact (fun _ ↦ a) continuous_const).mul hu) n
  exact ⟨v,hv,fun x g k ↦ by rw [he,mul_assoc]⟩

omit [IsTopologicalGroup G] in
theorem Rapid.continuous (h : Rapid r f) : Continuous f := by
  obtain ⟨v,_,he⟩ := h ℝ Unit _ (Word.compact (fun _ ↦ 1) continuous_const) 0
  have e : f = fun g ↦ v 0 g () := funext fun g ↦ by simp only [he,pow_zero,one_mul]
  rw [e]
  exact (ContinuousMap.evalCLM ℂ ()).continuous.comp (v 0).continuous

open Analysis.OpenCell.Kernel

omit [IsTopologicalGroup G] in
theorem Rapid.decays {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {B : G →* (D →L[ℝ] D)} (h : Rapid (size B) f) : Decays B f := by
  intro n
  obtain ⟨v,_,he⟩ := h ℝ Unit _ (Word.compact (fun _ ↦ 1) continuous_const) n
  refine ⟨‖v 0‖,fun g ↦ ?_⟩
  have e := ((v 0 g).norm_coe_le_norm ()).trans ((v 0).norm_coe_le_norm g)
  simpa only [he,one_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (size_pos B g)] using e

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
