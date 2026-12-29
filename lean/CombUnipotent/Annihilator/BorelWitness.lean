import CombUnipotent.Annihilator.StableHighest
import CombUnipotent.Annihilator.Scalar

/-! # Annihilators and finite Borel spaces in simple modules
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory
open scoped Classical

theorem Equivalent.ann_eq {U : Type} [Ring U] [Algebra ℂ U] {M N : Fibre U} (h : Equivalent M N) :
  M.ann = N.ann := by
  rcases h with ⟨e, he⟩
  apply le_antisymm
  · intro r hr
    apply BMSZ.Theory.Annihilator.mem.mpr
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [← he r v, BMSZ.Theory.Annihilator.mem.mp hr v, map_zero]
  · intro r hr
    apply BMSZ.Theory.Annihilator.mem.mpr
    intro v
    apply e.injective
    rw [he r v, BMSZ.Theory.Annihilator.mem.mp hr (e v), map_zero]

theorem Flag.Roots.simple_quotient_of_borel {D : LieData} {B : Flag D} (R : B.Roots) {M : Fibre D.U} (s : M.Simple) {W : Submodule ℂ M.V} (hw : B.BorelStable M W) (hf : FiniteDimensional ℂ W) (hn : W ≠ ⊥) :
  ∃ μ, R.IsSimpleQuotient μ M := by
  obtain ⟨μ, v, _, hv0, hrel⟩ := hw.highest hf hn R
  exact ⟨μ, s, v, hv0, hrel, PBW.generates s hv0⟩

theorem Standards.orbit_of_head {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y) (c : Central R) (ho : CentreOrbits R) {ν μ : B.Weight} (h : TypeAPacket.Over (c.χ ν) (Y.obj (Z.label μ)).ann) :
  ∃ w : R.weyl, w.val ν = μ := by
  exact (ho c ν μ).mp (Generalized.unique (generalized_of_over h)
    (generalized_of_over (Z.head c μ)) (Y.simple (Z.label μ)).1)

end BMSZ.Counting.Continuation.AV
