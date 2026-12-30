import CombUnipotent.AC.ReesSliceReading
import CombUnipotent.AC.TargetSymbols

/-! # The same comparison in the target vacuum convention
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q) {R : Type} [Ring R] [Algebra ℂ R]
    (ι : Affine.RingOf Q →ₐ[ℂ] R) (u : G →* Rˣ) (xs : DualPart)
    (W : ModuleCat.{0} R)
    {X : Type} [AddCommGroup X] [Module ℂ X] (N : HC s X)

theorem dual_value (hs : ClassicalCover s)
    (hw : validAt (ambient ι) u (Mixed.classes s xs) W)
    (he : letI := Module.compHom W (ambient ι)
      ∃ (F : HC.Filtration N) (e : W ≃ₗ[Poly V] F.levels.Gr),
        ∀ g w, e (move u W g w) = F.good.graded g (e w))
    (T : HC.Filtration N) :
    (Mixed.classes (dualCover s) xs).valid T.good.graded ∧
    (Mixed.classes (dualCover s) xs).value T.good.graded =
      cycleValue (ambient ι) u (Mixed.classes (dualCover s) xs) W := by
  let := Module.compHom W (ambient ι)
  obtain ⟨F,e,heq⟩ := he
  obtain ⟨hv,eq⟩ := Mixed.value_equiv (E := Mixed.classes (dualCover s) xs)
    (v := move u W) (w := F.good.graded) (Commutative.valid_dual hs hw) e heq
  have hp := (Mixed.domain_iff.mp ((Mixed.domain (dualCover s) xs _).mp hv)).2.1
  obtain ⟨_,ht,eq'⟩ := Commutative.independent_dual hs N F.good T.good F.agrees T.agrees hp
  exact ⟨ht,eq'.symm.trans eq.symm⟩

end BMSZ.AC.Rees
