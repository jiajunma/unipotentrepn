import CombUnipotent.Analysis.IntegralPolarSections
import CombUnipotent.Analysis.IntegralFockPolynomial

/-! # The diagonal action on the tensor fibre from the two polynomial actions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

universe u g w
variable {G : Type g} {H : Type*} [Group G] [Group H] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ι : Type u} [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) H a}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}


variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {xs : DualPart}

variable {s : Cover G Q} {t : Cover H P} {x : Module.End ℂ W} {z : ι → ℂ}
  {g : G} {k : H} {c : Polarized P Q xs α β}

variable {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {v : G → M →+ M}

open Regular
variable {d : Compatible s v} {l : (ι → ℂ) → G}

namespace PolynomialActions

open TensorProduct

variable (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
  (d : Compatible s v)

include m c in
omit [FiniteDimensional ℂ V] [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem invariant (g : G) (r : Poly W) (p : MvPolynomial ι ℂ) :
    a g (r • p) = r • a g p := by
  obtain ⟨w,hw,h⟩ := m.source g
  have he (z : ι → ℂ) :
      eval z (algebraMap (Poly W) (MvPolynomial ι ℂ) r) = ev (P.momentLeft Q (β z)) r := by
    rw [c.target_map,← aeval_eq_eval,pullback_eval,c.adj]
    rfl
  apply MvPolynomial.funext
  intro z
  rw [h,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,h,he,he,hw,
    P.momentLeft_howeAction Q P.isometryGroup.one_mem (s.compact _).1,mul_left_comm]
  rfl

include m c d in
omit [FiniteDimensional ℂ V] in
theorem tensor_map (g : G) (x : Module.End ℂ W) :
    ∃ R : Module.End ℂ (tensorFibre x (Poly V) (MvPolynomial ι ℂ) M), ∀ p y,
      R ((multiple _ (point x).asIdeal).mkQ (p ⊗ₜ[Poly V] y)) =
      (multiple _ (point x).asIdeal).mkQ (a g p ⊗ₜ[Poly V] v g y) := by
  let B := purePair (ι := ι) (Poly V) M x
  let A : Module.End ℂ (MvPolynomial ι ℂ) :=
    { toFun := a g
      map_add' := m.add g
      map_smul' := m.linear g }
  let J : Module.End ℂ M := { __ := v g, map_smul' := d.linear g }
  let L := (B.comp A).compl₂ J
  let D : MvPolynomial ι ℂ ⊗[Poly V] M →+ tensorFibre x (Poly V) (MvPolynomial ι ℂ) M :=
    TensorProduct.liftAddHom (LinearMap.toAddMonoidHom'.comp L.toAddMonoidHom) (by
      intro r p y
      change B (a g (r • p)) (v g y) = B (a g p) (v g (r • y))
      rw [m.semi c.adj c.source_map,d.semi]
      dsimp only [B]
      rw [purePair_apply,purePair_apply,smul_tmul])
  have ht (p y) : D (p ⊗ₜ[Poly V] y) = B (a g p) (v g y) := rfl
  let R : MvPolynomial ι ℂ ⊗[Poly V] M →ₗ[Poly W] tensorFibre x (Poly V) (MvPolynomial ι ℂ) M :=
    { __ := D
      map_smul' := by
        intro p y
        change D (p • y) = p • D y
        induction y using TensorProduct.inductionOn with
        | tmul q y =>
          rw [smul_tmul',ht,ht,m.invariant (c := c)]
          dsimp only [B]
          rw [purePair_apply,purePair_apply,← smul_tmul',map_smul]
        | add _ _ hi hj => rw [smul_add,map_add,hi,hj,map_add,smul_add] }
  have hk : multiple _ (point x).asIdeal ≤ R.ker := by
    apply Submodule.smul_le.mpr
    intro r hr y _
    rw [LinearMap.mem_ker,map_smul,scalar_fibre,show ev x r = 0 from RingHom.mem_ker.mp hr,zero_smul]
  exact ⟨((multiple _ (point x).asIdeal).liftQ R hk).restrictScalars ℂ,fun _ _ ↦ rfl⟩

include m c d in
omit [FiniteDimensional ℂ V] in
theorem action_exists (x : Module.End ℂ W) :
    ∃ ρ : G →* Module.End ℂ (tensorFibre x (Poly V) (MvPolynomial ι ℂ) M), PureAction a v x ρ := by
  choose R hR using fun g ↦ m.tensor_map (c := c) (d := d) g x
  refine ⟨{ toFun := R, map_one' := ?_, map_mul' := ?_ }, hR⟩
  · apply LinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := (multiple _ _).mkQ_surjective w
    induction u using TensorProduct.inductionOn with
    | tmul p y => rw [hR,m.one c.injective,d.one]; rfl
    | add _ _ hi hj => simp only [map_add,hi,hj]
  intro g l
  apply LinearMap.ext
  intro w
  obtain ⟨u,rfl⟩ := (multiple _ _).mkQ_surjective w
  induction u using TensorProduct.inductionOn with
  | tmul p y => rw [mul_apply_eq_comp,hR,hR,hR,m.mul c.injective,d.mul]
  | add _ _ hi hj => simp only [map_add,hi,hj]

end PolynomialActions

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
