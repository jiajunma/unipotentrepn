import CombUnipotent.AC.ReesReadPolynomial
import CombUnipotent.AC.ReesReadEquivariant
import CombUnipotent.AC.ReesGoodRecurrence
import CombUnipotent.AC.TargetSymbols

/-! # A good filtration and the equivariant polynomial equivalence on the symbol fibre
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
    {G : Type} [Group G] {Q : ClassicalSpace V} {s : Cover G Q} [FiniteDimensional ℂ V]
    (M : HC s X) (ha : ∀ a, F.act a = M.D (HC.direction Q a))
    (hs : ∀ g n x, x ∈ F.space n → M.K g x ∈ F.space n)
    {W : Type} [AddCommGroup W] [Module ℂ W] [Module (Poly V) W] [IsScalarTower ℂ (Poly V) W]
    [Module.Finite (Poly V) W]
    (p : T →ₗ[ℂ] W) (hp : Function.Surjective p)
    (h : ∀ x, p x = 0 ↔ ∃ y, ∀ i, j x i = j y (i-1))
    (hd : ∀ (a : Coordinate V) (x : T), ∃ y,
      p y = MvPolynomial.X (R := ℂ) a • p x ∧ ∀ i, j y i = F.act a (j x (i-1)))

include hp h hd hs ha in
theorem read_filtration (u : G → W →+ W)
    (hk : ∀ g x, ∃ y, p y = u g (p x) ∧ ∀ i, j y i = M.K g (j x i)) :
    ∃ (hg : Good F M.K) (e : W ≃ₗ[Poly V] F.Gr),
      (∀ x, e (p x) = readSymbol F he b j hr x) ∧
      ∀ g w, e (u g w) = hg.graded g (e w) := by
  obtain ⟨e,heq⟩ := read_polynomial F he b j hr p hp h hd
  have hf := finite_symbol_of_axis F he b j hr p hp h hd
  have hg := good_of_symbol M F ha hf he hs
  exact ⟨hg,e,heq,read_equivariant F he b j hr p hp M.K hg u hk e heq⟩

end BMSZ.AC.Rees
