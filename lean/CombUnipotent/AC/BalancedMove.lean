import CombUnipotent.AC.ThetaExact
import CombUnipotent.AC.Regular
import CombUnipotent.Howe.AlgebraicCompact
import CombUnipotent.AC.CompactMean
import CombUnipotent.Analysis.IntegralPolarDiagonal

/-! # The two semilinear actions on the source balanced tensor -/

noncomputable section

namespace BMSZ.AC.Commutative
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  {M N : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N] [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {u : G → M →+ M} {v : G → N →+ N}
  (d : Compatible s u) (e : Compatible s v)
  {xs : DualPart} (c : Polarized P Q xs α β)

open TensorProduct

/-- Balance over the ambient source polynomial ring, keeping both vacuum sectors. -/
def moveAdd (g : G) : Pol ι ⊗[Poly V] M →+ Pol ι ⊗[Poly V] M :=
  let L := ((pureTensor V).comp (Z.polynomialSource g)).compl₂ (compactOp d g)
  TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp L.toAddMonoidHom) (by
    intro r p y
    change a g (r • p) ⊗ₜ[Poly V] u g y = a g p ⊗ₜ[Poly V] u g (r • y)
    rw [Z.actions.semi Z.chart.adj Z.src,d.semi,smul_tmul])

theorem moveAdd_tmul (g : G) (p : Pol ι) (y : M) :
    moveAdd Z d g (p ⊗ₜ[Poly V] y) = a g p ⊗ₜ[Poly V] u g y := rfl

def move (g : G) : Module.End ℂ (Pol ι ⊗[Poly V] M) where
  __ := moveAdd Z d g
  map_smul' r z := by
    change moveAdd Z d g (r • z) = r • moveAdd Z d g z
    induction z using TensorProduct.inductionOn with
    | tmul p y => rw [smul_tmul',moveAdd_tmul,moveAdd_tmul,Z.actions.linear,smul_tmul']
    | add _ _ hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

theorem move_tmul (g : G) (p : Pol ι) (y : M) :
    move Z d g (p ⊗ₜ[Poly V] y) = a g p ⊗ₜ[Poly V] u g y := rfl

theorem move_mul (g h : G) (z : Pol ι ⊗[Poly V] M) :
    move Z d g (move Z d h z) = move Z d (g*h) z := by
  induction z using TensorProduct.inductionOn with
  | tmul p y =>
    rw [move_tmul,move_tmul,move_tmul,d.mul,
      Z.actions.mul (LinearMap.ker_eq_bot.mpr Z.chart.injective)]
  | add _ _ hx hy => simp only [map_add,hx,hy]

include c in
theorem move_target (r : Poly W) (g : G) (z : Pol ι ⊗[Poly V] M) :
    r • move Z d g z = move Z d g (r • z) := by
  induction z using TensorProduct.inductionOn with
  | tmul p y =>
    rw [smul_tmul',move_tmul,move_tmul,Z.actions.invariant (c := c),smul_tmul']
  | add _ _ hx hy => simp only [map_add,smul_add,hx,hy]

end BMSZ.AC.Commutative
