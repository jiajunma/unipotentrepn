import CombUnipotent.Howe.CentralRadical
import CombUnipotent.Howe.CoreColumns
import CombUnipotent.Howe.CoreMaximal

/-! # The fixed kernel of an arbitrary central character on column matrices -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.AdjointSpace Paper.JAMS.Family UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
open Counting.Continuation
variable {f : Family} {n : ℕ}

open Module BMSZ.Howe.JointTest BMSZ.Howe.JointTest.Adaptation BMSZ.AC
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit AC.Symbols
variable {V : Type} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}
  (b : Adaptation P n f) (χ : TypeAPacket.Character (f.U n))

theorem comap_coatom {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) {I : TwoSidedIdeal B} (hi : IsCoatom I) : IsCoatom (I.comap e) := by
  refine ⟨inverse_proper _ hi.1,?_⟩
  intro J hj
  by_contra hn
  apply inverse_proper e.symm hn
  apply hi.2
  refine lt_of_le_not_ge ?_ ?_
  · intro y hy
    rw [TwoSidedIdeal.mem_comap]
    apply hj.le
    rw [TwoSidedIdeal.mem_comap,AlgEquiv.apply_symm_apply]
    exact hy
  · intro h
    apply hj.not_ge
    intro x hx
    rw [TwoSidedIdeal.mem_comap]
    apply h
    rw [TwoSidedIdeal.mem_comap,AlgEquiv.symm_apply_apply]
    exact hx

def columnFixed : Set (algebra P) := {u | b.columnEnvelope u ∈ fixedKernel χ}

theorem column_stable (g : P.isometryGroup) (u : algebra P) (hu : u ∈ columnFixed b χ) :
    Isometry.twist g u ∈ columnFixed b χ := by
  have h : b.columnEnvelope u ∈ f.invariants n := by
    obtain ⟨z,hz,hf,_⟩ := hu
    rwa [← hz]
  rwa [(b.columnEnvelope_fixed u).mp h g]

theorem column_lift {I : TwoSidedIdeal (f.U n)} (h : OverFixed χ I) :
    Isometry.StableOver (columnFixed b χ) (I.comap b.columnEnvelope) := by
  refine ⟨inverse_proper _ h.1, fun _ hu ↦ h.2.1 hu,?_⟩
  intro g u hu
  rw [TwoSidedIdeal.mem_comap,columnEnvelope_twist]
  exact h.2.2 _ _ hu

theorem column_return {J : TwoSidedIdeal (algebra P)} (h : Isometry.StableOver (columnFixed b χ) J) :
    OverFixed χ (J.comap b.columnEnvelope.symm) := by
  refine ⟨inverse_proper _ h.1,?_,?_⟩
  · intro u hu
    apply h.2.1
    change b.columnEnvelope (b.columnEnvelope.symm u) ∈ fixedKernel χ
    rwa [AlgEquiv.apply_symm_apply]
  intro g u hu
  obtain ⟨g,rfl⟩ := b.isometryMatrix_surjective g
  obtain ⟨u,rfl⟩ := b.columnEnvelope.surjective u
  rw [TwoSidedIdeal.mem_comap,AlgEquiv.symm_apply_apply] at hu
  rw [TwoSidedIdeal.mem_comap,← columnEnvelope_twist,AlgEquiv.symm_apply_apply]
  exact h.2.2 g u hu

theorem column_maximum {M : TwoSidedIdeal (f.U n)} (hm : IsGreatest {I | OverFixed χ I} M) :
    IsGreatest {J | Isometry.StableOver (columnFixed b χ) J} (M.comap b.columnEnvelope) := by
  refine ⟨column_lift b χ hm.1,?_⟩
  intro J hJ u hu
  apply (TwoSidedIdeal.mem_comap _).mpr
  apply hm.2 (column_return b χ hJ)
  rw [TwoSidedIdeal.mem_comap,AlgEquiv.symm_apply_apply]
  exact hu

include b in
theorem fixed_le_maximal [FiniteDimensional ℂ V] {I : TwoSidedIdeal (f.U n)} (hi : OverFixed χ I) :
    I ≤ TypeAPacket.maximal (duflo f n) χ := by
  obtain ⟨M,hM⟩ := fixed_greatest χ
  have hj := TypeAPacket.maximal_spec (duflo f n) χ
  have h := Isometry.greatest_le_maximal (column_stable b χ) (column_maximum b χ hM)
    (comap_coatom b.columnEnvelope hj.1) (by
      rintro u ⟨z,hz,_,hχ⟩
      rw [SetLike.mem_coe,TwoSidedIdeal.mem_comap,← hz]
      exact hj.2 z hχ)
  intro u hu
  obtain ⟨x,rfl⟩ := b.columnEnvelope.surjective u
  exact h (show x ∈ M.comap b.columnEnvelope from hM.2 hi hu)

end BMSZ.Theory.CentralTrace
