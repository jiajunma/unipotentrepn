import CombUnipotent.Howe.AdjointAverage
import CombUnipotent.Howe.FiniteDirections
import CombUnipotent.Analysis.NativeChains

/-!
# Finite length of any smooth moderate dual

Take the annihilator inside the compact finite vectors. The resulting
strictly order reversing map on algebraic submodules transports both
chain conditions. No closedness of those submodules is used.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open MeasureTheory QuotientDual StarExact.Decay BMSZ.Analysis.SectionTen.Moment

namespace HarishChandra
variable {G K E Y V I : Type} [Group G] [Group K]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [AddCommGroup V] [Module ℂ V]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (Y →L[ℂ] Y)} {J : Pairing E Y}
  {i : K →* G} {P : Paths V G I} {D : Differential P π} {B : Differential P σ}

theorem length_of_separation (b : QuotientDual.Paired π σ J)
    (hinv : ∀ j t, (P.line j t)⁻¹ = P.line j (-t))
    (hs : Stable (π := π) i D (finiteSpace i π)) (h : FiniteLength (π := σ) i B)
    (sep : ∀ (M : Parts (π := π) i D) (x : E), x ∈ finiteSpace i π → x ∉ M.val →
      ∃ y ∈ finiteSpace i σ, (∀ u ∈ M.val, J u y = 0) ∧ J x y ≠ 0) :
    FiniteLength (π := π) i D := by
  let ann (M : Parts (π := π) i D) :=
    finiteSpace i σ ⊓ M.val.dualAnnihilator.comap J.flip
  have mem (M : Parts (π := π) i D) (y) :
      y ∈ ann M ↔ y ∈ finiteSpace i σ ∧ ∀ u ∈ M.val, J u y = 0 :=
    and_congr_right fun _ ↦ M.val.mem_dualAnnihilator (J.flip y)
  have stable (M) : Stable (π := σ) i B (ann M) := by
    refine ⟨inf_le_left, ?_, ?_⟩
    · intro k y hy
      obtain ⟨hy, ht⟩ := (mem M y).mp hy
      refine (mem _ _).mpr ⟨h.stable.2.1 _ _ hy, fun x hx ↦ ?_⟩
      rw [b.adjoint, ← map_inv]
      exact ht _ (M.prop.2.1 _ _ hx)
    intro j y hy
    obtain ⟨hy, ht⟩ := (mem M y).mp hy
    refine (mem _ _).mpr ⟨h.stable.2.2 _ _ hy, fun x hx ↦ ?_⟩
    rw [transpose b hinv D B, ht _ (M.prop.2.2 _ _ hx), neg_zero]
  let f (M) : Parts (π := σ) i B := ⟨ann M,stable M⟩
  have ha : StrictAnti f := by
    intro M N hlt
    change ann N < ann M
    refine lt_iff_le_not_ge.mpr ⟨inf_le_inf_left _ (Submodule.comap_mono ?_),?_⟩
    · exact Submodule.dualAnnihilator_anti hlt.le
    intro he
    obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_lt (show M.val < N.val from hlt)
    obtain ⟨y,hy,hM,hxy⟩ := sep M x (N.prop.1 hx) hn
    exact hxy (((mem N y).mp (he ((mem M y).mpr ⟨hy,hM⟩))).2 x hx)
  exact ⟨hs,(InvImage.wf f h.dcc).mono (fun _ _ e ↦ ha e),
    (InvImage.wf f h.acc).mono (fun _ _ e ↦ ha e)⟩

end HarishChandra

namespace InductionStep.ClassicalGroup.Duality
open HarishChandra Theory Theory.InducedUnitary BMSZ.Howe.Scale
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

theorem opposite_dual {A : ClassicalGroup} {d : A.CoverData} {X U : Action A.G}
    {J : Pairing X.V U.V} (hx : CasselmanWallach d (operators X))
    (hu : SmoothModerate A (operators U)) (b : QuotientDual.Paired (operators X) (operators U) J) :
    Contragredient d (operators X) (operators U) J := by
  obtain ⟨D,hd⟩ := hx.length
  obtain ⟨B⟩ := smooth_differential hu d
  have := hu.poly
  have := hx.poly
  have := hx.count
  have := separating (X := X.V)
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have := hx.complete
  have hσ (x) : Continuous fun k : A.native.K ↦ operators X (A.native.K.subtype k)⁻¹ x :=
    (hx.strong x).comp continuous_subtypeVal.inv
  have h := OpenCell.Compact.flip_paired b
  refine ⟨hx,⟨hu,B,length_of_separation h ?_ (hu.finite_stable d B) hd ?_⟩,b⟩
  · intro j t
    have l := (A.native.axes d.finite).axis j
    exact inv_eq_of_mul_eq_one_right (by rw [← l.add,add_neg_cancel,l.zero])
  exact fun M _ ha hn ↦ algebraic_separation h (adjoint_admissible hx hu b)
    (fun u ↦ (hu.strong u).comp continuous_subtypeVal) hσ (accepts_compact hσ)
    M.val M.prop.1 M.prop.2.1 ha hn

end InductionStep.ClassicalGroup.Duality
end BMSZ.Analysis.SectionTen
