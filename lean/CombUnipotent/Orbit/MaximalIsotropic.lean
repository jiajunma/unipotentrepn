import CombUnipotent.Orbit.WittIndex
import CombUnipotent.Orbit.FlagConjugacy

/-!
# The maximal subspace in JAMS Definition 6.6

Maximality means maximality under inclusion among all totally isotropic
complex subspaces stable under J. All dimensions below are complex dimensions.
-/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module Analysis

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P Q : Submodule ℂ V} {s : Kind}

theorem maximal_iff (hs : RowType C s 0) :
    Maximal (Isotropic C) P ↔ Isotropic C P ∧ finrank ℂ P = limit s C.gradingSignature := by
  have hm := greatest hs
  constructor
  · intro h
    have hl := hm.2 (show finrank ℂ P ∈ _ from ⟨P,h.1,rfl⟩)
    obtain ⟨ha,hb,he⟩ := (exists_iff hs).mp hm.1
    obtain ⟨Q,hq,hi,hr⟩ := h.1.extend_to hs hl ha hb he
    exact ⟨h.1,by rw [h.eq_of_le hi hq,hr]⟩
  · rintro ⟨hp,hr⟩
    refine ⟨hp,fun Q hq hle ↦ ?_⟩
    have hu := hm.2 (show finrank ℂ Q ∈ _ from ⟨Q,hq,rfl⟩)
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hu.trans_eq hr.symm))).ge

theorem exists_maximal (hs : RowType C s 0) :
    ∃ P, Maximal (Isotropic C) P := by
  obtain ⟨P,hp,hr⟩ := (greatest hs).1
  exact ⟨P,(maximal_iff hs).mpr ⟨hp,hr⟩⟩

theorem maximal_partner (hs : RowType C s 0) (h : Maximal (Isotropic C) P) :
    Maximal (Isotropic C) (opposite C P) := by
  rw [maximal_iff hs,opposite_dim]
  exact ⟨h.1.partner,((maximal_iff hs).mp h).2⟩

/-- The same compact isometry carries both members of the pair to the new ones. -/
theorem maximal_transitive (hs : RowType C s 0)
    (hp : Maximal (Isotropic C) P) (hq : Maximal (Isotropic C) Q) :
    ∃ f : V ≃ₗ[ℂ] V, f ∈ C.compactGroup ∧ P.map f.toLinearMap = Q ∧
      (opposite C P).map f.toLinearMap = opposite C Q := by
  obtain ⟨f,hf,he⟩ := hp.1.compact_transitive hq.1
    (((maximal_iff hs).mp hp).2.trans ((maximal_iff hs).mp hq).2.symm)
  refine ⟨f,hf,he,?_⟩
  subst Q
  apply le_antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨f x,Submodule.mem_map_of_mem hx,hf.2 x⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨C.L x,Submodule.mem_map_of_mem hx,(hf.2 x).symm⟩

theorem complement_iff_half (hp : Isotropic C P) :
    IsCompl P (opposite C P) ↔ 2 * finrank ℂ P = finrank ℂ V := by
  constructor
  · intro h
    simpa only [opposite_dim, two_mul] using Submodule.finrank_add_eq_of_isCompl h
  · intro he
    exact (Submodule.isCompl_iff_disjoint _ _
      (by rw [opposite_dim,← two_mul,he])).mpr hp.disjoint

theorem complement_iff_no_middle (hp : Isotropic C P) :
    IsCompl P (opposite C P) ↔ middle C P = ⊥ := by
  rw [hp.complement_iff_half,← Submodule.finrank_eq_zero]
  have := hp.dimension
  omega

theorem maximal_of_complement (hp : Isotropic C P) (h : IsCompl P (opposite C P)) :
    Maximal (Isotropic C) P := by
  refine ⟨hp,fun Q hq hle ↦ ?_⟩
  have he := hp.complement_iff_half.mp h
  have hu := hq.dimension
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) (by omega))).ge

/-- In type D* the two grades always have the same dimension, but the
maximal J-stable isotropic subspace has even dimension. -/
theorem complement_iff_signature (hs : RowType C s 0) (h : Maximal (Isotropic C) P) :
    IsCompl P (opposite C P) ↔
      C.gradingSignature.1 = C.gradingSignature.2 ∧
        (quaternionic s → C.gradingSignature.1 % 2 = 0) := by
  rw [h.1.complement_iff_half,← C.gradingSignature_sum,((maximal_iff hs).mp h).2]
  simp only [limit]
  split
  · next hq => simp only [hq,forall_true_left]; omega
  · next hq =>
      constructor
      · intro he
        exact ⟨by omega,fun ha ↦ (hq ha).elim⟩
      · rintro ⟨he,_⟩
        omega

theorem zero (C : ClassicalSpace V) (h : finrank ℂ V = 0) :
    Maximal (Isotropic C) ⊥ ∧ IsCompl (⊥ : Submodule ℂ V) (opposite C ⊥) := by
  have hc := (bot C).complement_iff_half.mpr (by simp [h])
  exact ⟨(bot C).maximal_of_complement hc,hc⟩

end BMSZ.Orbit.Isotropic
