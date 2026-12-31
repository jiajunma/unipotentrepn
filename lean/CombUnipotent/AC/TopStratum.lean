import CombUnipotent.AC.SaturatedVariety
import CombUnipotent.AC.CentralScalars
import CombUnipotent.AC.ClassicalReductive
import CombUnipotent.AC.DimensionInputs
import CombUnipotent.Annihilator.OrbitInput

/-! # Maximal classical stratum from a primitive ideal and all component translates -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [FiniteDimensional ℂ V]


open BMSZ.AC.Isometry Symbols DualSpace

variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  {s : Cover G Q} {M : HC s X}

theorem quotient_le (e : SimpleImage M.fibre) :
    (enveloping (matrixLie Q)).av e.Q ⊆ (enveloping (matrixLie Q)).av M.fibre := by
  apply PBW.antitone
  intro r hr
  apply mem.mpr
  intro y
  obtain ⟨x,rfl⟩ := e.surj y
  rw [← e.linear,mem.mp hr x,map_zero]

/-- The only primitive-ideal theorem used here is the specified single-orbit result. -/
theorem maximal (h : (data Q).SingleOrbit) (s : Cover G Q) : TopStratum s := by
  intro _ X _ _ M hi
  obtain ⟨⟨e⟩,ht⟩ := components s X M hi
  obtain ⟨χ,_,hj⟩ := central (data Q) e.Q e.simple
  obtain ⟨O,he⟩ := h (reductive Q) χ e.Q.ann hj
  obtain ⟨ys,hne,hc,hd⟩ := stratum (Q := Q) (J := e.Q.ann) O he
  refine ⟨ys,hne,?_,hd.trans (dim_mono (quotient_le e))⟩
  rw [HC.bounded,(ht e).2.2]
  exact Set.iUnion_subset fun k ↦ hc (image s k)

/-- Issue 190, conditional on Issue 140 on the actual skew Lie algebra. -/
theorem top_stratum [BMSZ.Counting.Continuation.AV.PrimitiveOrbit (data Q)] (s : Cover G Q) :
    TopStratum s :=
  maximal BMSZ.Counting.Continuation.AV.PrimitiveOrbit.irreducible s

end BMSZ.AC.ClassicalOrbit
