import CombUnipotent.AC.ReesSliceReading
import CombUnipotent.AC.TargetSymbols

/-! # Reading the common top class on every good filtration of the module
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

theorem filtration_value (hw : validAt (ambient ι) u (Mixed.classes s xs) W)
    (he : letI := Module.compHom W (ambient ι)
      ∃ (F : HC.Filtration N) (e : W ≃ₗ[Poly V] F.levels.Gr),
        ∀ g w, e (move u W g w) = F.good.graded g (e w))
    (T : HC.Filtration N) :
    (∃ m, power T.levels.Gr (output Q xs) m = ⊥) ∧
    (Mixed.classes s xs).valid T.good.graded ∧
    (Mixed.classes s xs).value T.good.graded =
      cycleValue (ambient ι) u (Mixed.classes s xs) W := by
  let := Module.compHom W (ambient ι)
  obtain ⟨F,e,heq⟩ := he
  obtain ⟨hv,eq⟩ := Mixed.value_equiv (E := Mixed.classes s xs)
    (v := move u W) (w := F.good.graded) hw e heq
  have hp := (Mixed.domain_iff.mp ((Mixed.domain s xs _).mp hv)).2.1
  obtain ⟨hq,_,ht,eq'⟩ := Mixed.independent N F.good T.good F.agrees T.agrees hp
  exact ⟨hq,ht,eq'.symm.trans eq.symm⟩

end BMSZ.AC.Rees
