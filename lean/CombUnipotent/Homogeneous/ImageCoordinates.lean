import CombUnipotent.Homogeneous.LinearSymbols
import CombUnipotent.Homogeneous.SymbolCharacter

/-! # Point fibres, pullback and bilinear maps in vector coordinates -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {A : CoordAlg K X} {χ : A →ₐ[K] K}
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {v u : X → V} {a b : V}

theorem PolynomialVector.bilinear {T : Type*} [AddCommGroup T] [Module K T]
    [FiniteDimensional K W] {w : X → W} (hv : PolynomialVector A v)
    (hw : PolynomialVector A w) (B : V →ₗ[K] W →ₗ[K] T) :
    PolynomialVector A (fun x ↦ B (v x) (w x)) :=
  PolynomialVector.apply (T := fun x ↦ B (v x)) (fun y ↦ hv.linear (B.flip y)) hw

theorem PolynomialVector.symbols_le_of_linear (h : PolynomialVector A v) :
    linearSymbols (K := K) v ≤ A := symbols_le h

theorem RegularPull.of_linear {z : Y → V} {f : X → Y}
    (h : PolynomialVector A (fun x ↦ z (f x))) :
    RegularPull A (linearSymbols (K := K) z) f := RegularPull.symbols_of h

theorem eval_linearSymbols [FiniteDimensional K V] {x y : X} :
    evalAt (linearSymbols (K := K) v) x = evalAt (linearSymbols (K := K) v) y ↔ v x = v y := by
  constructor
  · intro h
    let e := (Module.finBasis K V).equivFun
    apply e.injective
    funext j
    exact DFunLike.congr_fun h ⟨_,polynomial_linearSymbols (K := K) v
      ((LinearMap.proj j).comp e.toLinearMap)⟩
  · intro h
    apply AlgHom.ext
    intro f
    obtain ⟨p,hp⟩ := symbols_iff.mp f.property
    rw [evalAt_apply,evalAt_apply,← hp,← hp]
    exact congrArg (fun w : V ↦ MvPolynomial.eval (fun l : Module.Dual K V ↦ l w) p) h

end BMSZ.Homogeneous
