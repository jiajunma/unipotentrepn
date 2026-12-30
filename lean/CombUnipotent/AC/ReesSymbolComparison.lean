import CombUnipotent.AC.ReesFiltrationValue
import CombUnipotent.AC.ReesDualValue
import CombUnipotent.AC.ReesDualFamily
import CombUnipotent.AC.ReesTopReading

/-! # All good symbols and both vacuum conventions on the common top support
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres
open BMSZ.Orbit.Levi
open Homogeneous hiding Poly

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q) {R : Type} [Ring R] [Algebra ℂ R]
    (ι : Affine.RingOf Q →ₐ[ℂ] R) (u : G →* Rˣ) (xs : DualPart)
    (W : ModuleCat.{0} R)
    (Y : ModuleCat.{0} R)
    (hc : ∀ g a, ι (Affine.action s g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
    {X : Type} [AddCommGroup X] [Module ℂ X] (N : HC s X)

include hc in
theorem symbol_comparison (hs : ClassicalCover s) (hx : finiteOver ι W) (hy : finiteOver ι Y)
    (hr : rationalDomain s u W) (ht : rationalDomain s u Y)
    (hp : points ι W = points ι Y)
    (h : sameClass.{0} (withinSet ι (rationalDomain s u) (points ι W)) W Y)
    (hb : symbolSupport ι W ⊆ shapeClosure Q xs)
    (he : letI := Module.compHom W (ambient ι)
      ∃ (F : HC.Filtration N) (e : W ≃ₗ[Poly V] F.levels.Gr),
        ∀ g w, e (move u W g w) = F.good.graded g (e w)) :
    ∃ (z : KGroup s xs) (z' : KGroup (dualCover s) xs),
      realizes s ι u xs W z ∧ realizes s ι u xs Y z ∧
      realizes (dualCover s) ι u xs W z' ∧ realizes (dualCover s) ι u xs Y z' ∧
      ∀ T : HC.Filtration N, (∃ m, power T.levels.Gr (output Q xs) m = ⊥) ∧
        (Mixed.classes s xs).valid T.good.graded ∧
        (Mixed.classes (dualCover s) xs).valid T.good.graded ∧
        (Mixed.classes s xs).value T.good.graded = z ∧
        (Mixed.classes (dualCover s) xs).value T.good.graded = z' ∧
        Bundles.cycle hs xs T.good.graded = Bundles.extend hs xs z ∧
        T.targetCycle hs xs = Bundles.extend (dual_classical hs) xs z' := by
  have hw := valid_on_support ι W s u hc hx hr hb
  have hY := valid_within ι W s u hc hx hb Y ⟨ht,(onSet_iff ι).mpr ⟨hy,hp.ge⟩⟩
  have hdual (Z : ModuleCat.{0} R) (hZ : validAt (ambient ι) u (Mixed.classes s xs) Z) :
      validAt (ambient ι) u (Mixed.classes (dualCover s) xs) Z := by
    let := Module.compHom Z (ambient ι)
    exact Commutative.valid_dual hs (v := move u Z) hZ
  refine ⟨_,_,realizes_value s ι u xs W hw,?_,realizes_value (dualCover s) ι u xs W
    (hdual W hw),?_,?_⟩
  · rw [same_cycle ι W s u hc Y hx hy hr ht hp h hb]
    exact realizes_value s ι u xs Y hY
  · rw [dual_family s ι u xs W Y hc hs hx hy hr ht hp h hb]
    exact realizes_value (dualCover s) ι u xs Y (hdual Y hY)
  intro T
  obtain ⟨hm,hv,eq⟩ := filtration_value s ι u xs W N hw he T
  obtain ⟨hv',eq'⟩ := dual_value s ι u xs W N hs hw he T
  exact ⟨hm,hv,hv',eq,eq',congrArg (Bundles.extend hs xs) eq,
    congrArg (Bundles.extend (dual_classical hs) xs) eq'⟩

end BMSZ.AC.Rees
