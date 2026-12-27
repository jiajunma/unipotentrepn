import CombUnipotent.Analysis.OpenCellCompactJetVariation

/-! # Adjoint coordinates along a compact group -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
namespace Derivative
variable {K E H : Type*} [Group K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {σ : K →* (E →L[ℂ] E)} {P : Set (ℝ → K)}
  [Group H] [TopologicalSpace H] [TopologicalSpace K] [CompactSpace K]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {τ : H →* (E →L[ℂ] E)} {i : K →* H} {L : Set (ℝ → H)} {A B : E →L[ℂ] E}
  {Y : Set (E →L[ℂ] E)}


def generators (σ : K →* (E →L[ℂ] E)) (P : Set (ℝ → K)) : Set (E →L[ℂ] E) :=
  {A | ∃ p ∈ P, Diff σ p A}

def Along (P : Set (ℝ → K)) (c : K → ℂ) : Prop :=
  Continuous c ∧ ∀ p ∈ P, DifferentiableAt ℝ (c ∘ p) 0

/-- Factorizations in axes of the ambient group, varying with a compact parameter.
Only the first Taylor coefficients in the real variable need regularity on the compact group. -/
inductive Product (P : Set (ℝ → K)) (L : Set (ℝ → H)) : (K → ℝ → H) → Prop
  | one : Product P L (fun _ _ ↦ 1)
  | axis {p : ℝ → H} (hp : p ∈ L) (hd : Direction p) {a : K → ℝ → ℝ}
      (ha : ∀ k, ContDiff ℝ 2 (a k)) (hz : ∀ k, a k 0 = 0)
      (hc : Along P (fun k ↦ ↑(deriv (a k) 0))) : Product P L (fun k t ↦ p (a k t))
  | mul {p q : K → ℝ → H} (hp : Product P L p) (hq : Product P L q) :
      Product P L (fun k t ↦ p k t * q k t)

variable {p : K → ℝ → H}

omit [Group K] [CompactSpace K] in
theorem Product.zero (h : Product P L p) (k : K) : p k 0 = 1 := by
  induction h with
  | one => rfl
  | axis _ hd _ hz _ => simp only [hz,hd.zero]
  | mul _ _ hf hg => simp only [hf,hg,one_mul]

omit [Group K] [CompactSpace K] in
theorem Product.expansion (h : Product P L p) (hw : WeakOn τ L) :
    ∃ (n : ℕ) (T : Fin n → E →L[ℂ] E) (c : Fin n → K → ℂ),
      (∀ j, T j ∈ generators τ L) ∧ (∀ j, Along P (c j)) ∧
      ∀ k, Diff τ (p k) (∑ j, c j k • T j) := by
  induction h with
  | one =>
    refine ⟨0,Fin.elim0,Fin.elim0,(fun j ↦ j.elim0),(fun j ↦ j.elim0),fun _ x ↦ ?_⟩
    unfold delta
    simp
  | @axis d hd hs a ha hz hc =>
    obtain ⟨T,hT⟩ := (hw d hd).derivative
    refine ⟨1,fun _ ↦ T,fun _ k ↦ ↑(deriv (a k) 0),fun _ ↦ ⟨d,hd,hT⟩,
      fun _ ↦ hc,fun k ↦ ?_⟩
    rw [Fin.sum_univ_one]
    exact fun x ↦ axis_chain hs (hw d hd) hT (ha k) (hz k) x
  | mul hf hg ih₁ ih₂ =>
    obtain ⟨n,T,c,hT,hc,ht⟩ := ih₁
    obtain ⟨m,R,b,hR,hb,hr⟩ := ih₂
    refine ⟨n+m,Fin.append T R,Fin.append c b,?_,?_,fun k ↦ ?_⟩
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro a; simpa only [Fin.append_left] using hT a
      · intro a; simpa only [Fin.append_right] using hR a
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro a; simpa only [Fin.append_left] using hc a
      · intro a; simpa only [Fin.append_right] using hb a
    · simpa only [Fin.sum_univ_add,Fin.append_left,Fin.append_right] using
        (ht k).mul (hr k) (hf.zero k) (hg.zero k)

def Coordinates (i : K →* H) (P : Set (ℝ → K)) (L : Set (ℝ → H)) : Prop :=
  ∀ d ∈ L, ∃ p, Product P L p ∧
    ∀ k, p k =ᶠ[𝓝 (0 : ℝ)] fun t ↦ i k * d t * (i k)⁻¹

def Change (σ : K →* (E →L[ℂ] E)) (P : Set (ℝ → K)) (Y : Set (E →L[ℂ] E)) : Prop :=
  ∀ A ∈ Y, ∃ (n : ℕ) (T : Fin n → E →L[ℂ] E) (c : Fin n → K → ℂ),
    (∀ j, T j ∈ Y) ∧ (∀ j, Along P (c j)) ∧
    ∀ k x, σ k (A x) = ∑ j, c j k • T j (σ k x)

omit [CompactSpace K] in
theorem Coordinates.change (h : Coordinates i P L) (hw : WeakOn τ L) :
    Change (τ.comp i) P (generators τ L) := by
  rintro A ⟨d,hd,hA⟩
  obtain ⟨p,hp,hg⟩ := h d hd
  obtain ⟨n,T,c,hT,hc,ht⟩ := hp.expansion hw
  refine ⟨n,T,c,hT,hc,fun k x ↦ ?_⟩
  have he (t) (hu : p k t = i k * d t * (i k)⁻¹) :
      τ (p k t) (τ (i k) x) = τ (i k) (τ (d t) x) := by
    have mul (l m : H) : τ (l*m) x = τ l (τ m x) := by rw [map_mul]; rfl
    rw [← mul,← mul,hu,inv_mul_cancel_right]
  have hi := (τ (i k)).continuous.continuousAt.tendsto.comp (hA x)
  have hj := ht k (τ (i k) x)
  have hsum (s : Finset (Fin n)) (y : E) :
      (∑ j ∈ s, c j k • T j) y = ∑ j ∈ s, c j k • T j y := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,← ih]; rfl
  rw [hsum] at hj
  apply tendsto_nhds_unique hi
  refine hj.congr' ?_
  filter_upwards [step_lim.eventually (hg k)] with m hm
  simp only [Function.comp_apply,delta,map_smul,map_sub,he _ hm,he 0 (hg k).eq_of_nhds]


end Derivative

end Compact
end BMSZ.Analysis.OpenCell
