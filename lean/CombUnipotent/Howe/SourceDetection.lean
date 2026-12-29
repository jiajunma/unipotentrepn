import CombUnipotent.Howe.SourceCoefficients
import CombUnipotent.Howe.OpenCoefficient

/-!
# Detection of source occurrence and of the common kernel

The full lift has enough continuous functionals to detect every
nonzero class. Testing the pure classes recovers exactly the common
kernel of all continuous source intertwiners.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe

attribute [local instance] Two.model_poly CompletedTensor.polynormable
  StarExact.full_smul StarExact.full_t2

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {J : Pairing X.V U.V}

def SourceOccurs (P : SchrödingerPair S A) (X : Action A.G) : Prop :=
  ∃ (T : P.sourceMaps X) (w : Model P.dim), T.val w ≠ 0

theorem sourceOccurs_iff (P : SchrödingerPair S A) (X : Action A.G) :
    P.SourceOccurs X ↔ P.sourceKernel X ≠ ⊤ := by
  constructor
  · rintro ⟨T,w,hw⟩ e
    exact hw ((P.mem_sourceKernel X w).mp (e.symm ▸ Submodule.mem_top) T)
  intro h
  by_contra hn
  apply h
  exact top_unique fun w _ ↦ (P.mem_sourceKernel X w).mpr fun T ↦
    Classical.byContradiction fun he ↦ hn ⟨T,w,he⟩

variable [PolynormableSpace ℂ U.V]
  (a : Contragredient P.source (operators X) (operators U) J)

include a

theorem sourceKernel_iff (w : Model P.dim) :
    w ∈ P.sourceKernel X ↔
      ∀ u, (differences P.ω (operators U)).mkQ (pureTensor u w) = 0 := by
  rw [mem_sourceKernel]
  constructor
  · intro h u
    have := Moment.separating_quotient (S := differences P.ω (operators U))
      (StarExact.relations_closed _)
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro M
    rw [← sourceCoefficient_value a M w u,h,map_zero,LinearMap.zero_apply,map_zero]
  intro h T
  obtain ⟨M,rfl⟩ := (sourceCoefficient_bijective (P := P) a).surjective T
  apply a.pairing.left
  intro u
  rw [sourceCoefficient_value,h,map_zero]

theorem source_occurrence :
    P.SourceOccurs X ↔ Nontrivial (LiftSpace P.ω (operators U)) := by
  rw [sourceOccurs_iff]
  constructor
  · intro h
    by_contra hn
    have := not_nontrivial_iff_subsingleton.mp hn
    exact h (top_unique fun w _ ↦ (sourceKernel_iff a w).mpr fun _ ↦ Subsingleton.elim _ _)
  intro hn he
  let b := P.fullProjection U
  have h (u w) : b.restrict.B u w = 0 :=
    (sourceKernel_iff a w).mp (he.symm ▸ Submodule.mem_top) u
  have hb : b.map = 0 := CompletedTensor.ext _ _ h
  obtain ⟨z,hz⟩ := exists_ne (0 : LiftSpace P.ω (operators U))
  obtain ⟨w,rfl⟩ := b.onto z
  exact hz (DFunLike.congr_fun hb w)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
