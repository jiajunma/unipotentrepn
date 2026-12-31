import CombUnipotent.Annihilator.WallCells

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical

/-- Coordinate extraction commutes with pulling a basis back along an injection. -/
theorem basisIn_coordinates {I J V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (b : Basis I ℂ U) (j : J ↪ I) (f : V →ₗ[ℂ] U)
    (hinj : Function.Injective f)
    (he : LinearMap.range f = basal b (Set.range j)) (x : V) (k : J) :
    (basisIn b j f hinj he).repr x k = b.repr (f x) (j k) := by
  classical
  have h : (basisIn b j f hinj he).coord k = (b.coord (j k)).comp f := by
    apply (basisIn b j f hinj he).ext
    intro l
    simp only [Module.Basis.coord_apply, LinearMap.comp_apply, basisIn_apply,
      Basis.repr_self, Finsupp.single_apply]
    rw [j.injective.eq_iff]
  have hx := congrArg (fun g : V →ₗ[ℂ] ℂ => g x) h
  simpa only [Module.Basis.coord_apply, LinearMap.comp_apply] using hx

end BMSZ.Counting.Continuation.AV
