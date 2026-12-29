import CombUnipotent.Annihilator.LabelledLayer
import CombUnipotent.Annihilator.SeriesCharacters

/-! # Composition series for the enlarged highest weight category -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D}
variable {X : Type} [AddCommGroup X] [Module ℂ X] [Module D.U X] [tower : IsScalarTower ℂ D.U X]

namespace Flag.Roots
variable (R : B.Roots)
variable {I : Type} (Y : HighestLabels B I)

include R in
theorem of_composition (hf : B.LocallyFinite (differentiated D.U X))
    (h : IsFiniteLength D.U X) : ∃ l, Series (differentiated D.U X) Y.obj ⊤ l := by
  obtain ⟨s,hb,ht⟩ := isFiniteLength_iff_exists_compositionSeries.mp h
  suffices ∀ i, ∃ l, Series (differentiated D.U X) Y.obj ((s i).restrictScalars ℂ) l by
    have he := this (Fin.last _)
    change ∃ l, Series (differentiated D.U X) Y.obj (s.last.restrictScalars ℂ) l at he
    rwa [ht,Submodule.restrictScalars_top] at he
  intro i
  induction i using Fin.induction with
  | zero =>
    change ∃ l, Series (differentiated D.U X) Y.obj (s.head.restrictScalars ℂ) l
    rw [hb,Submodule.restrictScalars_bot]
    exact ⟨[],.nil⟩
  | succ i ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨j,⟨f⟩⟩ := R.labelled_layer (tower := tower) Y hf (s.step i)
    exact ⟨l ++ [j],.add hl (fun _ hx ↦ (s.step i).le hx) f⟩

theorem composition (ho : CentreOrbits R) (M : Fibre D.U) (h : B.Rep M) :
    ∃ l, Series M Y.obj ⊤ l := by
  let _ : Module D.U M.V := Module.compHom M.V M.d.toRingHom
  let _ : IsScalarTower ℂ D.U M.V := IsScalarTower.of_algebraMap_smul fun c v ↦ by
    change M.d (algebraMap ℂ D.U c) v = c • v
    rw [M.d.commutes]
    rfl
  exact R.of_composition (X := M.V) Y h.2 (R.finite_length (X := M.V) ho h)

theorem finite_highest (ho : CentreOrbits R) : FiniteHighest Y :=
  R.finite_of_series (R.composition Y ho)

theorem highest_existence (ho : CentreOrbits R) : HighestExistence R := by
  obtain ⟨Z,_⟩ := R.skeleton
  have hf := R.finite_highest Z ho
  exact ⟨_,Z,hf,R.presentations_of_finite hf⟩

end Flag.Roots
end BMSZ.Counting.Continuation.AV
