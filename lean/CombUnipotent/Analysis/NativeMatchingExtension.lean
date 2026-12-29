import CombUnipotent.Analysis.NativeDenseRadical
import CombUnipotent.Analysis.NativePureMajorant

/-! # Completing the positive quotient map in the original projective topology -/

noncomputable section
namespace BMSZ.Analysis.Positive.Matching
open CompletedTensor

variable {E V T R : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [AddCommGroup R] [Module ℂ R] [TopologicalSpace R]
  {J : Pairing E V} {F : Form E} {a : T →L⋆[ℂ] R}
  {D : Pairing (CompletedTensor E T) (CompletedTensor V R)}
  {Y G : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [Group G] {ρ : G →* (Y →L[ℂ] Y)}
  {B : Form Y}

/-- The dense-domain quotient is only used to supply Hilbert vectors.
The seminorms in the conclusion of the pure tensor estimate live on
the original factors. -/
theorem PureMajorant.complete (h : PureMajorant J F a D)
    (hk : Function.Injective (first F J)) (hd : DenseRange (first F J))
    (U : UnitaryForm (fun g ↦ ρ g) B)
    (L : CompletedTensor (domain F J) T →L[ℂ] Y)
    (he : ∀ u v, B (L u) (L v) = D (tensor F J T v) (conjMap (second F J) a u)) :
    ∃ A : CompletedTensor E T →L[ℂ] U.space.H,
      ∀ u, A (tensor F J T u) = U.space.embed (L u) := by
  obtain ⟨p,q,hp,hq,hb⟩ := h
  let S : Y →L[ℂ] U.space.H := ⟨U.space.embed, U.space.continuous U⟩
  refine extend_completed (first F J) hk hd (S.comp L) hp hq (fun x y ↦ ?_)
  apply le_of_sq_le_sq _ (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  change ‖U.space.embed (L (pureTensor x y))‖^2 ≤ _
  rw [U.space.norm, he, tensor_pure, conjMap_pure]
  exact hb x y

variable [IsTopologicalAddGroup V] [IsTopologicalAddGroup T] [IsTopologicalAddGroup R]

theorem PureMajorant.descend (h : PureMajorant J F a D)
    (hc : Continuous fun z : CompletedTensor E T × CompletedTensor V R ↦ D z.1 z.2)
    (hk : Function.Injective (first F J)) (hd : DenseRange (first F J))
    (hj : DenseRange (second F J)) (ha : DenseRange a)
    (U : UnitaryForm (fun g ↦ ρ g) B)
    (L : CompletedTensor (domain F J) T →L[ℂ] Y)
    (he : ∀ u v, B (L u) (L v) = D (tensor F J T v) (conjMap (second F J) a u))
    (act : G → CompletedTensor E T →L[ℂ] CompletedTensor E T)
    (actQ : G → (CompletedTensor E T ⧸ D.ker) → (CompletedTensor E T ⧸ D.ker))
    (hq : ∀ g x, actQ g (D.ker.mkQ x) = D.ker.mkQ (act g x))
    (hv : ∀ g u, ∃ v, act g (tensor F J T u) = tensor F J T v ∧ ρ g (L u) = L v) :
    ∃ P, UnitaryForm actQ P ∧ ∀ u v,
      P (D.ker.mkQ (tensor F J T u)) (D.ker.mkQ (tensor F J T v)) =
        D (tensor F J T v) (conjMap (second F J) a u) := by
  obtain ⟨A,hA⟩ := h.complete hk hd U L he
  have hi : DenseRange (tensor F J T) :=
    map_denseRange_of_denseRange (first F J) (ContinuousLinearMap.id ℂ T) hd
      (Function.surjective_id.denseRange)
  apply unitary_of_dense (L := A) hc hi (conjMap_dense _ _ hj ha) _ act actQ hq
  · intro g u v
    obtain ⟨z,hz,ez⟩ := hv g u
    obtain ⟨w,hw,ew⟩ := hv g v
    rw [hz,hw,hA,hA,hA,hA,U.space.pair,U.space.pair,← ez,← ew,U.invariant]
  intro u v
  rw [hA,hA,U.space.pair,he]

end BMSZ.Analysis.Positive.Matching
