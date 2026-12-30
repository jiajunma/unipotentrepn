import CombUnipotent.Howe.CoreColumns

/-! # The inverse image of the fixed kernel is independent of the adapted basis -/

noncomputable section
namespace BMSZ.Howe.JointTest.Adaptation
open Module BMSZ.Theory.Paper.JAMS BMSZ.AC
open Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit
open Orbit Orbit.Levi Counting.Continuation BMSZ.Theory.Annihilator
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}
  {n : ℕ} {f : Family} (b : Adaptation P n f)

open BMSZ.AC.Symbols Family UniversalEnvelopingAlgebra

variable (c : Adaptation P n f)

def transition : P.isometryGroup :=
  ⟨b.change c,b.change_form c⟩

theorem column_transition (u : algebra P) :
    c.columnEnvelope (AC.Isometry.twist (b.transition c) u) = b.columnEnvelope u := by
  have e : c.columnEnvelope.toAlgHom.comp (AC.Isometry.twist (b.transition c)).toAlgHom =
      b.columnEnvelope.toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change c.columnEnvelope (AC.Isometry.twist (b.transition c) (ι ℂ X)) =
      b.columnEnvelope (ι ℂ X)
    rw [AC.Isometry.twist_gen,columnEnvelope_gen,columnEnvelope_gen]
    apply congrArg
    apply Subtype.ext
    exact b.lieChange_entry c X
  exact DFunLike.congr_fun e u

theorem columnKernel_subset (l : List ℤ) : b.columnKernel l ⊆ c.columnKernel l := by
  intro u hu
  have e := b.column_transition c u
  rw [b.columnKernel_fixed l u hu] at e
  change c.columnEnvelope u ∈ f.kernel n l
  rw [e]
  exact hu

theorem columnKernel_eq (l : List ℤ) : b.columnKernel l = c.columnKernel l :=
  Set.Subset.antisymm (b.columnKernel_subset c l) (c.columnKernel_subset b l)

end BMSZ.Howe.JointTest.Adaptation
