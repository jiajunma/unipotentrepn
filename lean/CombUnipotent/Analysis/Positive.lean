import CombUnipotent.Analysis.PositiveTest
import CombUnipotent.Analysis.PositiveForm
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Theorem 6.15 via Lemma 6.16

The CHH88 and HLS11 inputs are explicit implications for the two unitary actions.
They do not mention the smooth tensor product, its integral form or its quotient.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory
open scoped InnerProductSpace

variable {G : Type*} [Group G] [MeasurableSpace G]
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

abbrev Action (G P : Type*) [Group G] [NormedAddCommGroup P] [InnerProductSpace ℂ P] :=
  G →* (P ≃ₗᵢ[ℂ] P)

def coeff (π : Action G P) (x y : P) (g : G) : ℂ := ⟪x, π g y⟫_ℂ

def KFinite (K : Subgroup G) (τ : Action G Q) (y : Q) : Prop :=
  Module.Finite ℂ (Submodule.span ℂ (Set.range fun k : K ↦ τ k y))

/-- The coefficient of the diagonal of a finite sum of elementary tensors. -/
def gram (π : Action G P) (τ : Action G Q) {r : ℕ}
    (u : Fin r → P) (v : Fin r → Q) (g : G) : ℂ :=
  ∑ i, ∑ j, coeff π (u i) (u j) g * coeff τ (v i) (v j) g

/-- External Theorem 1 of CHH88, specialized to the second action.
The predicate W denotes weak containment in the regular representation. -/
def CHH88 (dg : Measure G) (τ : Action G Q) (W : Prop) : Prop :=
  ∀ S : Submodule ℂ Q, Dense (S : Set Q) →
    (∀ y : S, ∀ p : ℝ, 2 < p → Integrable (fun g ↦ ‖coeff τ y y g‖ ^ p) dg) → W

/-- External Theorem A.5 of HLS11 in the form of Lemma 6.16. -/
def HLS11 (dg : Measure G) (K : Subgroup G) (π : Action G P) (τ : Action G Q)
    (Ξ : G → ℂ) (W : Prop) : Prop :=
  W → ∀ (r : ℕ) (u : Fin r → P) (v : Fin r → Q), (∀ i, KFinite K τ (v i)) →
    (∀ i j, Integrable (fun g ↦ coeff π (u i) (u j) g * Ξ g) dg) →
    Integrable (gram π τ u v) dg ∧ Nonnegative (∫ g, gram π τ u v g ∂dg)

variable {dg : Measure G} {s : Kind} {n d N : ℕ} {μ : ℝ}
  {K : Subgroup G} {π : Action G P} {τ : Action G Q} {W : Prop}
  {D : Data dg s n d N μ}

/-- The only exceptional input concerns zero rank symplectic groups and
two-dimensional orthogonal groups, which are amenable even in the split case. -/
theorem weak (chh : CHH88 dg τ W)
    (edge : (((s = .C ∨ s = .M) ∧ d = 0) ∨ (s = .D ∧ d = 2)) → W)
    (S : Submodule ℂ Q) (hd : Dense (S : Set Q))
    (hb : ∀ y : S, D.Last (coeff τ y y)) : W := by
  by_cases h : 0 < cut s d ∨ s.nu d < cut s d
  · exact chh S hd (fun y ↦ D.powers (hb y) h)
  · exact edge (exceptional s d h)

variable {X : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {A : Form E}

/-- The smooth tensor splitting and the defining integral (6.7) on pure tensors.
Elements of X may be pairs of vectors in the original representation and the
residual oscillator. The second oscillator contributes a dense space S. -/
structure Split (D : Data dg s n d N μ) (K : Subgroup G) (π : Action G P)
    (τ : Action G Q) (X : Type*) (A : Form E) where
  S : Submodule ℂ Q
  denseS : Dense (S : Set Q)
  finite : ∀ y : S, KFinite K τ y
  left : X → P
  tensor : X → S → E
  dense : Dense {z : E | ∃ (r : ℕ) (x : Fin r → X) (y : Fin r → S),
    z = ∑ i, tensor (x i) (y i)}
  first : ∀ x x', D.First (coeff π (left x) (left x'))
  last : ∀ y y' : S, D.Last (coeff τ y y')
  pure : ∀ x x' y y', A (tensor x y) (tensor x' y') =
    ∫ g, coeff π (left x) (left x') g * coeff τ y y' g ∂dg

namespace Split
variable (B : Split D K π τ X A)

/-- Identify the finite sum of (6.7) with the integral in Lemma 6.16.
Every mixed coefficient is proved integrable before the sums are moved. -/
theorem expand {r : ℕ} (x : Fin r → X) (y : Fin r → B.S) :
    A (∑ i, B.tensor (x i) (y i)) (∑ i, B.tensor (x i) (y i)) =
      ∫ g, gram π τ (fun i ↦ B.left (x i)) (fun i ↦ y i) g ∂dg := by
  let f := fun (i j : Fin r) g ↦
    coeff π (B.left (x i)) (B.left (x j)) g * coeff τ (y i) (y j) g
  have hf (i j : Fin r) : Integrable (f i j) dg :=
    D.product (B.first _ _) (B.last _ _)
  simp only [map_sum,LinearMap.sum_apply,B.pure,gram]
  rw [Finset.sum_comm,integral_finsetSum _ (f := fun i g ↦ ∑ j, f i j g)
    (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hf i j))]
  exact Finset.sum_congr rfl (fun i _ ↦ (integral_finsetSum Finset.univ (fun j _ ↦ hf i j)).symm)

/-- Lemma 6.16 applies to all finite sums in the specified dense space. -/
theorem finite_positive (hls : HLS11 dg K π τ D.xi W) (hw : W)
    {r : ℕ} (x : Fin r → X) (y : Fin r → B.S) :
    Nonnegative (A (∑ i, B.tensor (x i) (y i)) (∑ i, B.tensor (x i) (y i))) := by
  rw [B.expand]
  exact (hls hw r _ _ (fun i ↦ B.finite (y i)) (fun i j ↦ D.weighted (B.first _ _))).2

include B in
/-- Theorem 6.15, positivity of the continuous form before quotienting. -/
theorem positive (chh : CHH88 dg τ W)
    (edge : (((s = .C ∨ s = .M) ∧ d = 0) ∨ (s = .D ∧ d = 2)) → W)
    (hls : HLS11 dg K π τ D.xi W) (hc : Continuous fun z : E × E ↦ A z.1 z.2) :
    ∀ z, Nonnegative (A z z) := by
  have hw := weak chh edge B.S B.denseS (fun y ↦ B.last y y)
  apply extend hc B.dense
  rintro _ ⟨r,x,y,rfl⟩
  exact B.finite_positive hls hw x y

include B in
/-- Theorem 6.15 on the actual quotient by the left kernel.
The action data express invariance of (6.8) and equivariance of the quotient map. -/
theorem theorem_6_15 {L : Type*} [ContinuousAdd E] (chh : CHH88 dg τ W)
    (edge : (((s = .C ∨ s = .M) ∧ d = 0) ∨ (s = .D ∧ d = 2)) → W)
    (hls : HLS11 dg K π τ D.xi W) (hc : Continuous fun z : E × E ↦ A z.1 z.2)
    (act : L → E → E) (actQ : L → (E ⧸ A.ker) → (E ⧸ A.ker))
    (hi : ∀ g x y, A (act g x) (act g y) = A x y)
    (hq : ∀ g x, actQ g (A.ker.mkQ x) = A.ker.mkQ (act g x)) :
    ∃ F : Form (E ⧸ A.ker), UnitaryForm actQ F ∧ ∀ x y, F (A.ker.mkQ x) (A.ker.mkQ y) = A x y := by
  have hp := B.positive chh edge hls hc
  exact ⟨descended hp, unitary hp hc act actQ hi hq, descended_mk hp⟩

end Split
end BMSZ.Analysis.Positive
