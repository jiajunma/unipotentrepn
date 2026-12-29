import CombUnipotent.AC.ReesReadKernel
import CombUnipotent.AC.ReesReadCoordinate
import CombUnipotent.AC.ReesCoordinateMap

/-! # Polynomial identification from the scaled coordinate actions
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular
open Filtered

variable {V X T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup T] [Module ℂ T] (F : Layers V X) (he : ∀ x, ∃ n, x ∈ F.space n)
    (b : ℤ) (j : T →ₗ[ℂ] (ℤ → X))
    (hr : j.range = ((Natural.levels F he).delay b).rees)
    {W : Type} [AddCommGroup W] [Module ℂ W] [Module (Poly V) W] [IsScalarTower ℂ (Poly V) W]
    (p : T →ₗ[ℂ] W) (hp : Function.Surjective p)
    (h : ∀ x, p x = 0 ↔ ∃ y, ∀ i, j x i = j y (i-1))
    (hd : ∀ (a : Coordinate V) (x : T), ∃ y,
      p y = MvPolynomial.X (R := ℂ) a • p x ∧ ∀ i, j y i = F.act a (j x (i-1)))

include hp h hd in
theorem read_polynomial :
    ∃ e : W ≃ₗ[Poly V] F.Gr, ∀ x, e (p x) = readSymbol F he b j hr x := by
  obtain ⟨e,heq⟩ := read_equivalence F he b j hr p hp h
  have hx (a : Coordinate V) (w : W) :
      e (MvPolynomial.X (R := ℂ) a • w) = MvPolynomial.X (R := ℂ) a • e w := by
    obtain ⟨x,rfl⟩ := hp w
    obtain ⟨y,hy,hy'⟩ := hd a x
    rw [← hy,heq,heq,read_coordinate F he b j hr a x y hy']
  let f : W →ₗ[Poly V] F.Gr :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := coordinate_extension e.toLinearMap hx }
  exact ⟨LinearEquiv.ofBijective f e.bijective,heq⟩

include hp h hd hr in
theorem finite_symbol_of_axis [Module.Finite (Poly V) W] :
    Module.Finite (Poly V) F.Gr := by
  obtain ⟨e,_⟩ := read_polynomial F he b j hr p hp h hd
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

end BMSZ.AC.Rees
