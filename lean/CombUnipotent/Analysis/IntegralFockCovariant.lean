import CombUnipotent.Analysis.IntegralFockInvariant

/-! # The locally finite compact action on the balanced tensor -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open MeasureTheory Module TensorProduct
open scoped Classical TensorProduct

variable {ι V W M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [IsScalarTower ℂ (Poly V) (Pol ι)] [IsScalarTower ℂ (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {K G : Type*} [Group K] [TopologicalSpace K] {a : G → Pol ι → Pol ι} {u : G → M →+ M}

def pureTensor (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Algebra (Poly V) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
    [SMulCommClass (Poly V) ℂ (Pol ι)] [Module (Poly V) M] [IsScalarTower ℂ (Poly V) M] :
    Pol ι →ₗ[ℂ] M →ₗ[ℂ] Pol ι ⊗[Poly V] M :=
  LinearMap.mk₂ ℂ (fun p x ↦ p ⊗ₜ[Poly V] x)
    add_tmul (fun _ _ _ ↦ (smul_tmul' _ _ _).symm) tmul_add tmul_smul

/-- It suffices to use a compact group mapping into the group defining the
coinvariants. The vacuum character is allowed on the polynomial tensor factor. -/
structure Covariant (K V : Type*) [Group K] [TopologicalSpace K]
    [AddCommGroup V] [Module ℂ V] [Algebra (Poly V) (Pol ι)] [Module (Poly V) M]
    (a : G → Pol ι → Pol ι) (u : G → M →+ M) where
  incl : K → G
  ring : PolynomialMotion K ι
  twist : Motion K (Pol ι)
  base : Motion K M
  first : ∀ k p, twist.op k p = a (incl k) p
  last : ∀ k x, base.op k x = u (incl k) x
  compatible : ∀ k (r : Poly V), ∃ s : Poly V,
    (∀ p, twist.op k (r • p) = s • twist.op k p) ∧
    ∀ x, base.op k (r • x) = s • base.op k x
  semi : ∀ k p q, twist.op k (p*q) = ring.op k p * twist.op k q

namespace Covariant
variable (D : Covariant K V a u)

def onPure (k : K) : Pol ι →ₗ[ℂ] M →ₗ[ℂ] Pol ι ⊗[Poly V] M :=
  ((pureTensor V).comp (D.twist.op k)).compl₂ (D.base.op k)

def onAdd (k : K) : Pol ι ⊗[Poly V] M →+ Pol ι ⊗[Poly V] M :=
  TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp (D.onPure k).toAddMonoidHom) (by
    intro r p x
    obtain ⟨s,hp,hx⟩ := D.compatible k r
    change D.twist.op k (r • p) ⊗ₜ[Poly V] D.base.op k x =
      D.twist.op k p ⊗ₜ[Poly V] D.base.op k (r • x)
    rw [hp,hx,smul_tmul])

theorem onAdd_tmul (k : K) p x :
    D.onAdd k (p ⊗ₜ[Poly V] x) = D.twist.op k p ⊗ₜ[Poly V] D.base.op k x := rfl

def tensor : Motion K (Pol ι ⊗[Poly V] M) where
  op k := {
    __ := D.onAdd k
    map_smul' c z := by
      change D.onAdd k (c • z) = c • D.onAdd k z
      induction z using TensorProduct.inductionOn with
      | tmul p x => rw [smul_tmul',D.onAdd_tmul,map_smul,D.onAdd_tmul,smul_tmul']
      | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add] }
  mul k l z := by
    change D.onAdd (k*l) z = D.onAdd k (D.onAdd l z)
    induction z using TensorProduct.inductionOn with
    | tmul p x => simp only [D.onAdd_tmul,D.twist.mul,D.base.mul]
    | add x y hx hy => simp only [map_add,hx,hy]
  finite z := by
    change FiniteMap (fun k ↦ D.onAdd k z)
    induction z using TensorProduct.inductionOn with
    | tmul p x => exact (D.twist.finite p).bilinear (D.base.finite x) (pureTensor V)
    | add x y hx hy => simp only [map_add]; exact hx.add hy

theorem semi_tensor (k : K) (p : Pol ι) (z : Pol ι ⊗[Poly V] M) :
    D.tensor.op k (p • z) = D.ring.op k p • D.tensor.op k z := by
  change D.onAdd k (p • z) = D.ring.op k p • D.onAdd k z
  induction z using TensorProduct.inductionOn with
  | tmul q x =>
    rw [smul_tmul',D.onAdd_tmul,D.onAdd_tmul,smul_tmul']
    exact congrArg (fun r ↦ r ⊗ₜ[Poly V] D.base.op k x) (D.semi k p q)
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]

theorem modulo (W : Type*) [AddCommGroup W] [Module ℂ W] [Algebra (Poly W) (Pol ι)]
    [SMulCommClass (Poly V) (Poly W) (Pol ι)] (k : K) (z : Pol ι ⊗[Poly V] M) :
    (diagonal (Poly V) (Poly W) a u).mkQ (D.tensor.op k z) =
      (diagonal (Poly V) (Poly W) a u).mkQ z := by
  induction z using TensorProduct.inductionOn with
  | tmul p x =>
    change (diagonal _ _ a u).mkQ (D.onAdd k (p ⊗ₜ[Poly V] x)) = _
    rw [D.onAdd_tmul,D.first,D.last,diagonal_eq]
  | add x y hx hy => simp only [map_add,hx,hy]

end Covariant
end BMSZ.Analysis.SectionTen.Moment.Fock
