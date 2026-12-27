import CombUnipotent.Analysis.IntegralPolarActual
import CombUnipotent.Analysis.IntegralFockAlgebraic

/-! # Inverse target character and the action on lifted modules -/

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

def dualCover (t : Cover H P) : Cover H P where
  rep := t.rep
  compact := t.compact
  onto := t.onto
  vacuum :=
    { toFun k := t.vacuum k⁻¹
      map_one' := by simp
      map_mul' := fun k l ↦ by simp [mul_comm] }

namespace PolynomialActions

open TensorProduct

variable (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β)

include m c in
omit [FiniteDimensional ℂ V] [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem target_one (p : MvPolynomial ι ℂ) : b.move 1 p = p := by
  obtain ⟨q,hq,h⟩ := m.target 1
  apply MvPolynomial.funext
  intro z
  have he : q z = z := by
    apply LinearMap.ker_eq_bot.mp c.injective
    rw [hq,inv_one,map_one]; rfl
  rw [h,he,map_one,one_mul]

include m c in
omit [FiniteDimensional ℂ V] [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem target_mul (k l : H) (p : MvPolynomial ι ℂ) :
    b.move (k*l) p = b.move k (b.move l p) := by
  obtain ⟨q,hq,h⟩ := m.target k
  obtain ⟨r,hr,h'⟩ := m.target l
  obtain ⟨w,hw,h''⟩ := m.target (k*l)
  apply MvPolynomial.funext
  intro z
  have he : w z = r (q z) := by
    apply LinearMap.ker_eq_bot.mp c.injective
    rw [hw,hr,hq,mul_inv_rev,map_mul]
    ext x
    rfl
  rw [h'',h,h',he,map_mul,mul_assoc]

include m c in
omit [FiniteDimensional ℂ V] [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem target_semi (k : H) (r : Poly W) (p : MvPolynomial ι ℂ) :
    b.move k (r • p) = rename (conjugate (t.rep k⁻¹)) r • b.move k p := by
  obtain ⟨w,hw,h⟩ := m.target k
  have he (r : Poly W) (z : ι → ℂ) :
      eval z (algebraMap (Poly W) (MvPolynomial ι ℂ) r) = ev (P.momentLeft Q (β z)) r := by
    rw [c.target_map,← aeval_eq_eval,pullback_eval,c.adj]
    rfl
  apply MvPolynomial.funext
  intro z
  rw [h,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,h,he,he,conjugate_eval,hw,
    P.momentLeft_howeAction Q (t.compact _).1 Q.isometryGroup.one_mem,mul_left_comm]

include m c in
omit [FiniteDimensional ℂ V] [Module ℂ M] [IsScalarTower ℂ (Poly V) M] in
theorem target_compatible (v : G → M →+ M) :
    Compatible (dualCover t) (b.action v) where
  one w := by
    obtain ⟨r,rfl⟩ := (diagonal _ _ a v).mkQ_surjective w
    induction r using TensorProduct.inductionOn with
    | tmul p y => rw [b.action_tmul,m.target_one (c := c)]
    | add _ _ hi hj => simp only [map_add,hi,hj]
  mul k l w := by
    obtain ⟨r,rfl⟩ := (diagonal _ _ a v).mkQ_surjective w
    induction r using TensorProduct.inductionOn with
    | tmul p y => rw [b.action_tmul,b.action_tmul,b.action_tmul,m.target_mul (c := c)]
    | add _ _ hi hj => simp only [map_add,hi,hj]
  linear k c' w := by
    obtain ⟨r,rfl⟩ := (diagonal _ _ a v).mkQ_surjective w
    induction r using TensorProduct.inductionOn with
    | tmul p y =>
      rw [← LinearMap.map_smul_of_tower,smul_tmul',b.action_tmul,b.action_tmul,
        LinearMap.map_smul_of_tower,← smul_tmul',LinearMap.map_smul_of_tower]
    | add _ _ hi hj => simp only [map_add,smul_add,hi,hj]
  semi k u w := by
    obtain ⟨r,rfl⟩ := (diagonal _ _ a v).mkQ_surjective w
    induction r using TensorProduct.inductionOn with
    | tmul p y =>
      rw [← map_smul,smul_tmul',b.action_tmul,b.action_tmul,
        m.target_semi (c := c),← smul_tmul',map_smul]
      rfl
    | add _ _ hi hj => simp only [map_add,smul_add,hi,hj]

end PolynomialActions

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
