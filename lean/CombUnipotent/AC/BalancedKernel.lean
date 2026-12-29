import CombUnipotent.AC.BalancedStrict
import CombUnipotent.AC.TopTensor
import CombUnipotent.AC.LiftProducts

/-! # Top exactness through the full source compact quotient -/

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

variable {f : M →ₗ[Poly V] N} (hf : ∀ g x, f (u g x) = v g (f x))

include hf in
theorem intertwines (g : G) (z : Pol ι ⊗[Poly V] M) :
    tensorMap (Poly W) (Pol ι) f (move Z d g z) =
      move Z e g (tensorMap (Poly W) (Pol ι) f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul p y => rw [move_tmul,tensorMap_tmul,tensorMap_tmul,move_tmul,hf]
  | add _ _ hx hy => simp only [map_add,hx,hy]

include Z in
theorem target_scalar (r : Poly W) (z : Pol ι ⊗[Poly V] M) :
    r • z = algebraMap (Poly W) (Pol ι) r • z := by
  induction z using TensorProduct.inductionOn with
  | tmul p y => rw [smul_tmul',smul_tmul',Algebra.smul_def r]; rfl
  | add _ _ hx hy => rw [smul_add,smul_add,hx,hy]

include Z d in
/-- Each kernel vector is zero after inverting the rank product. Only the larger
module needs regular compact coefficients. The orbit ideal need not kill it. -/
theorem exact_at_good_top (hs : ClassicalCover s) (hr : Rational s (compactOp e))
    (h : DualPart.RegularDescent xs (finrank ℂ V))
    (he : finrank ℂ V - xs.tail.sum ≤ 1)
    {x : Module.End ℂ W} {q : Poly W} (hx : x ∈ shape P xs) (hq : RankProduct xs x q)
    (hm : Mixed.OnSlice Q M)
    (hb : Symbols.support Q M ⊆ shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V)))
    (hn : Mixed.OnSlice Q N) (hi : Function.Injective f)
    (z : Theta (Poly V) (Poly W) a u) (hz : transfer (Poly W) a hf z = 0) :
    ∃ n : ℕ, q ^ n • z = 0 := by
  let C := Z.polar h ⟨x,hx⟩
  let D := Affine.frameOf (Module.finBasis ℂ Q.p)
  let L := (tensorMap (Poly W) (Pol ι) f).restrictScalars ℂ
  let T := q • (1 : Module.End ℂ (Pol ι ⊗[Poly V] M))
  have hk (y) (hy : L y = 0) : ∃ n : ℕ, (T ^ n) y = 0 := by
    obtain ⟨n,hz⟩ := Z.top_ambient_kernel D h he hx hq hm hb hn f hi y hy
    refine ⟨n,?_⟩
    rwa [show (T ^ n) y = q ^ n • y from Relative.scalar_power (k := ℂ) q n y,
      target_scalar Z,map_pow]
  obtain ⟨w,rfl⟩ := (diagonal (Poly V) (Poly W) a u).mkQ_surjective z
  have hw : L w ∈ Compact.delta (move Z e) := by
    rw [move_delta Z e C]
    exact (Submodule.Quotient.mk_eq_zero _).mp hz
  obtain ⟨n,hz⟩ := Compact.Strict.clear (f := L) (intertwines Z d e hf)
    (move_strict Z e hs hr) T (move_target Z d C q) hk w hw
  rw [move_delta Z d C,show (T ^ n) w = q ^ n • w from Relative.scalar_power (k := ℂ) q n w] at hz
  refine ⟨n,?_⟩
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hz

end BMSZ.AC.Commutative
