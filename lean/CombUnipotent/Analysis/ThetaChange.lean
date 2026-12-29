import CombUnipotent.Analysis.ThetaCompare
import CombUnipotent.Analysis.NativePrescribedDual

/-!
# Transporting a property of the native integral lift

The target action on the common quotient is fixed by its values on
representatives. In the unitarity application only one dual pairing
needs the estimate of Definition 6.14.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory Measure QuotientDual Symplectic Heisenberg
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {S A : ClassicalGroup}
  {E V W : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {τ : A.G →* (W →L[ℂ] W)}
  {J : Pairing E V} {J' : Pairing E W}

open BMSZ.Analysis.Positive RootDensity Symplectic.Two ActualMargins

namespace SchrödingerPair

variable {P : SchrödingerPair S A}
  {dg dg' : Measure A.G} [dg.IsHaarMeasure] [dg'.IsHaarMeasure]
  {p p' : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))}
  {q' : Seminorm ℂ (CompletedTensor W (Model P.dim))} {c c' : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (I' : MatrixIntegral dg' (coefficients π J') (fun g ↦ P.ω.coeff (1,g)) p' q' c')
  (b : Contragredient P.source π σ J) (b' : Contragredient P.source π τ J')

theorem quotient_action_iff {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {M N : Submodule ℂ X} (h : M = N)
    {r : G →* ((X ⧸ M) →L[ℂ] (X ⧸ M))} {t : G →* ((X ⧸ N) →L[ℂ] (X ⧸ N))}
    (a : G → X → X) (hr : ∀ g z, r g (M.mkQ z) = M.mkQ (a g z))
    (ht : ∀ g z, t g (N.mkQ z) = N.mkQ (a g z))
    (T : ∀ R : Submodule ℂ X, (G →* ((X ⧸ R) →L[ℂ] (X ⧸ R))) → Prop) :
    T M r ↔ T N t := by
  subst N
  have he : r = t := by
    ext g y
    obtain ⟨z,rfl⟩ := M.mkQ_surjective y
    rw [hr,ht]
  rw [he]

include b b'

theorem integral_property_iff
    (T : ∀ R : Submodule ℂ (CompletedTensor E (Model P.dim)),
      (S.G →* ((CompletedTensor E (Model P.dim) ⧸ R) →L[ℂ]
        (CompletedTensor E (Model P.dim) ⧸ R))) → Prop) :
    T I.form.ker ((Symplectic.target P.ω).onQuotient I) ↔
      T I'.form.ker ((Symplectic.target P.ω).onQuotient I') :=
  quotient_action_iff (integral_kernel_eq I I' b b')
    (fun g ↦ (Symplectic.target P.ω).onTensor E g) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) T

theorem integral_unitary_iff :
    (∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I t) K) ↔
      ∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I' t) K :=
  integral_property_iff I I' b b' (fun _ r ↦ ∃ K, UnitaryForm (fun t ↦ r t) K)

theorem integral_simple_iff :
    Positive.Irreducible (fun t ↦ ((Symplectic.target P.ω).onQuotient I t).toLinearMap) ↔
      Positive.Irreducible (fun t ↦ ((Symplectic.target P.ω).onQuotient I' t).toLinearMap) :=
  integral_property_iff I I' b b' (fun _ r ↦ Positive.Irreducible (fun t ↦ (r t).toLinearMap))

/-- Under JAMS 6.15 on one contragredient, unitarity holds for every
other realization for which an integral is given. -/
theorem unitary_change_pairing (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
    (h : ∃ F, UnitaryForm (fun g ↦ π g) F) (ho : Overconvergent S A π J) :
    ∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I' t) K := by
  obtain ⟨_,_,_,L,_,_,_,_,hp⟩ := P.unitary_contragredient b hs h ho dg'
  exact (integral_unitary_iff L I' b b').mp hp

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
