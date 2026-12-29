import CombUnipotent.Annihilator.Translation
import CombUnipotent.Annihilator.PBW

/-!
# The filtered tensor estimate and the translation principle for AV

The remaining filtered algebra input concerns matrices over a quotient
with the ordinary word filtration. It is independent of central characters,
cells, category O and real forms.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall BMSZ.Theory.MixedBound Module MvPolynomial
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical

variable {R 𝔤 : Type} [Ring R] [Algebra ℂ R] [AddCommGroup 𝔤] [Module ℂ 𝔤]
  {P : PBW 𝔤 R} {M N : Fibre R}

/-- On a Lie generator the tensor coproduct differs from a scalar diagonal
copy of the generator by a constant matrix. -/
structure FiniteTensor (P : PBW 𝔤 R) (M N : Fibre R) where
  n : ℕ
  Δ : R →ₐ[ℂ] Matrix (Fin n) (Fin n) R
  tensor : Fibre.Tensor Δ M N
  degree (X : 𝔤) (i j : Fin n) :
    ∃ c : ℂ, Δ (P.gen X).val i j =
      (if i = j then (P.gen X).val else 0) + algebraMap ℂ R c

namespace PBW

/-- A filtered-algebra proof obligation. Compare the cyclic filtration on
the image of Δ with its induced filtration in a finite matrix space over
R / Ann(M). A bounded shift and taking powers give this statement. -/
def TensorSymbols (P : PBW 𝔤 R) : Prop :=
  ∀ {M N : Fibre R}, FiniteTensor P M N →
    ∀ p : Poly P.filt.V, p • identity_symbol P.filt ∈ graded_ideal P.filt M.ann.asIdeal →
      ∃ k : ℕ, p ^ k • identity_symbol P.filt ∈ graded_ideal P.filt N.ann.asIdeal

def TensorBound (P : PBW 𝔤 R) : Prop :=
  ∀ {M N : Fibre R}, FiniteTensor P M N → P.av N ⊆ P.av M

theorem tensor_bound (h : P.TensorSymbols) : P.TensorBound := by
  rintro M N t ξ ⟨l,e,hl⟩
  refine ⟨l,e,fun p hp ↦ ?_⟩
  obtain ⟨k,hk⟩ := h t p hp
  have he := hl _ hk
  rw [map_pow] at he
  exact eq_zero_of_pow_eq_zero he

/-- A tensor subquotient. The containment alone suffices for this argument. -/
def Step (P : PBW 𝔤 R) (M N : Fibre R) : Prop :=
  ∃ T : Fibre R, Nonempty (FiniteTensor P M T) ∧ T.ann ≤ N.ann

theorem Step.of_factor {T : Fibre R} (F : FiniteTensor P M T)
    {U V : Submodule ℂ T.V} (q : Factor T N U V) : P.Step M N :=
  ⟨T,⟨F⟩,q.ann⟩

theorem Step.of_projection {T : Fibre R} (F : FiniteTensor P M T)
    {E : Translation R} (h : Fibre.Tensor E.Δ M T) (q : E.Output M N) : P.Step M N :=
  ⟨T,⟨F⟩,q.tensor_le h⟩

theorem Step.subset (e : P.Step M N) (h : P.TensorBound) : P.av N ⊆ P.av M := by
  obtain ⟨T,⟨t⟩,ht⟩ := e
  exact (P.antitone ht).trans (h t)

/-- The reverse step comes from adjunction for a surviving simple. -/
theorem translated (h : P.TensorBound) (toWall : P.Step M N) (back : P.Step N M) :
    P.av N = P.av M :=
  Set.Subset.antisymm (toWall.subset h) (back.subset h)

end PBW

end BMSZ.Counting.Continuation.AV
