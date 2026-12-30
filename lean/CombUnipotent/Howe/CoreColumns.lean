import CombUnipotent.Howe.CoreDimension
import CombUnipotent.Howe.HarishGroup
import CombUnipotent.Theory.JAMSClassicalCriterion

/-! # Stable ideals and the invariant kernel in column coordinates -/

noncomputable section
namespace BMSZ.Howe.JointTest.Adaptation
open Module BMSZ.Theory.Paper.JAMS BMSZ.AC
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit
open Orbit Orbit.Levi Counting.Continuation BMSZ.Theory.Annihilator
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}
  {n : ℕ} {f : Family} (b : Adaptation P n f)

open BMSZ.AC.Symbols Family

theorem inverse_proper {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) {I : TwoSidedIdeal B} (hI : I ≠ ⊤) : I.comap e ≠ ⊤ := by
  intro h
  apply hI
  apply top_unique
  intro u _
  obtain ⟨x,rfl⟩ := e.surjective u
  have hx : x ∈ I.comap e := by rw [h]; exact TwoSidedIdeal.mem_top _
  exact (TwoSidedIdeal.mem_comap _).mp hx

theorem column_core (I : TwoSidedIdeal (f.U n)) :
    Isometry.core (I.comap b.columnEnvelope) = (stablePart I).comap b.columnEnvelope := by
  ext x
  rw [Isometry.mem_core,TwoSidedIdeal.mem_comap,mem_stablePart]
  simp only [TwoSidedIdeal.mem_comap,columnEnvelope_twist]
  exact ⟨fun h g ↦ by obtain ⟨g,rfl⟩ := b.isometryMatrix_surjective g; exact h g,
    fun h g ↦ h (b.isometryMatrix g)⟩

variable {l : List ℤ} (hc : classicalSize f n) (hl : l.length = n/2)

def columnKernel (l : List ℤ) : Set (algebra P) :=
  {u | b.columnEnvelope u ∈ f.kernel n l}

theorem columnKernel_fixed (l : List ℤ) (u : algebra P) (hu : u ∈ b.columnKernel l)
    (g : P.isometryGroup) : Isometry.twist g u = u :=
  (b.columnEnvelope_fixed u).mp ((kernel_iff_fixed l _).mp hu).1 g

theorem columnKernel_stable (l : List ℤ) (g : P.isometryGroup)
    (u : algebra P) (hu : u ∈ b.columnKernel l) : Isometry.twist g u ∈ b.columnKernel l := by
  rwa [b.columnKernel_fixed l u hu g]

include hc hl

theorem column_over {I : TwoSidedIdeal (f.U n)} (hI : Over l I) :
    Isometry.StableOver (b.columnKernel l) (I.comap b.columnEnvelope) := by
  have hs := (over_fixed_iff (classicalChar f n l) (classical_kernel_character hc hl) I).mp hI
  refine ⟨inverse_proper _ hI.1,fun _ h ↦ hI.2.1 h,?_⟩
  intro g u hu
  rw [TwoSidedIdeal.mem_comap,columnEnvelope_twist]
  exact hs.2.2 _ _ hu

theorem inverse_column_over {J : TwoSidedIdeal (algebra P)}
    (hJ : Isometry.StableOver (b.columnKernel l) J) : Over l (J.comap b.columnEnvelope.symm) := by
  apply (over_fixed_iff (classicalChar f n l) (classical_kernel_character hc hl) _).mpr
  refine ⟨inverse_proper _ hJ.1,?_,?_⟩
  · rw [← classical_kernel_character hc hl]
    intro u hu
    change b.columnEnvelope.symm u ∈ J
    apply hJ.2.1
    change b.columnEnvelope (b.columnEnvelope.symm u) ∈ f.kernel n l
    rwa [AlgEquiv.apply_symm_apply]
  intro g u hu
  obtain ⟨g,rfl⟩ := b.isometryMatrix_surjective g
  obtain ⟨u,rfl⟩ := b.columnEnvelope.surjective u
  rw [TwoSidedIdeal.mem_comap,AlgEquiv.symm_apply_apply] at hu
  rw [TwoSidedIdeal.mem_comap,← columnEnvelope_twist,AlgEquiv.symm_apply_apply]
  exact hJ.2.2 g u hu

theorem column_greatest {M : TwoSidedIdeal (f.U n)} (hM : IsGreatest {I | Over l I} M) :
    IsGreatest {J | Isometry.StableOver (b.columnKernel l) J} (M.comap b.columnEnvelope) := by
  refine ⟨b.column_over hc hl hM.1,?_⟩
  intro J hJ u hu
  apply (TwoSidedIdeal.mem_comap _).mpr
  apply hM.2 (b.inverse_column_over hc hl hJ)
  rw [TwoSidedIdeal.mem_comap,AlgEquiv.symm_apply_apply]
  exact hu

end BMSZ.Howe.JointTest.Adaptation
