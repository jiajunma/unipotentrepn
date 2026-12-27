import CombUnipotent.Cartans.RealMatrixPacketDirection

/-! # The full continuation decomposition from direction comparisons -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

open RealTorus.Coherent RealTorus.Coherent.System

variable {G L V : Type} [Group G] [AddCommGroup L] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (M : T.Chambers) {P : System L V} {A : Coset T.ambient L}
  (D : P.Invariant A) (b : Basis T.Space ℂ P.space) (r : T.C → ℕ) (ν : L)

def CompareAt (A : Coset T.ambient L) (w : T.ambient) : Prop :=
  ∀ x, (b x).val (A.act w⁻¹ ν) - (-1 : ℂ) ^ T.turns M w x • (b (T.shift w x)).val ν ∈
    Submodule.span ℂ ((fun y ↦ (b y).val ν) '' T.lower r x)

theorem values_lower (x : T.Space) :
    Submodule.span ℂ ((fun y ↦ (T.rescale M b y).val ν) '' T.lower r x) =
    Submodule.span ℂ ((fun y ↦ (b y).val ν) '' T.lower r x) := by
  have he := congrArg (Submodule.map (values (P := P) ν)) (T.rescale_lower M b r x)
  simp only [previous,Submodule.map_span,Set.image_image] at he
  exact he

theorem normalized_values {w : T.ambient} (h : T.CompareAt M b r ν A w) :
    T.AtWeight (T.rescale M b) r ν A w := by
  intro x
  have he (y : T.Space) (μ : L) :
      (T.rescale M b y).val μ = T.mark M y • (b y).val μ := by
    rw [rescale_apply]
    rfl
  rw [he,he,T.values_lower,smul_smul,← T.adjustment,← smul_smul,← smul_sub]
  exact Submodule.smul_mem _ _ (h x)

theorem decomposition_from_directions (hν : Function.Injective (P.evaluation ν))
    {S : Set T.ambient} (hS : Subgroup.closure S = ⊤)
    (hs : ∀ w ∈ S, T.CompareAt M b r ν A w) :
    T.InducedDecomposition (continuation D) :=
  T.decomposition_at_weight D (T.rescale M b) r ν hν hS
    (fun w hw ↦ T.normalized_values M b r ν (hs w hw))

end BMSZ.Counting.Cartans.OrbitTable
