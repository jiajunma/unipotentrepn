import CombUnipotent.Analysis.IntegralPolarLift

/-! # Descent of local lifts modulo the point ideal, with a common denominator -/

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

variable {U : G → Fibre M (P.momentRight Q (β z))}

def lifts (d : Compatible s v) (Z : Set (ι → ℂ))
    (U : G → Fibre M (P.momentRight Q (β z))) : Ideal (MvPolynomial ι ℂ) where
  carrier := {e | ∃ F, Expression F ∧ ∀ y ∈ Z, ∀ g : G,
    howeAction (1,s.rep g⁻¹) (β z) = β y →
    (multiple M (point (P.momentRight Q (β z))).asIdeal).mkQ (d.twist g (F y)) =
      eval y e • U g}
  zero_mem' := ⟨_,Expression.constant 0,by simp⟩
  add_mem' := by
    rintro e f ⟨F,hF,h⟩ ⟨R,hR,hr⟩
    exact ⟨_,hF.add hR,fun y hy g hg ↦ by
      rw [map_add,map_add,h y hy g hg,hr y hy g hg,map_add,add_smul]⟩
  smul_mem' := by
    rintro e f ⟨F,hF,h⟩
    exact ⟨_,Expression.smul ⟨e,fun _ ↦ rfl⟩ hF,fun y hy g hg ↦ by
      rw [map_smul,LinearMap.map_smul_of_tower,h y hy g hg,smul_eq_mul,map_mul,mul_smul]⟩

omit [FiniteDimensional ℂ V] [Fintype ι] in
omit [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem lift_eq {y : ι → ℂ} {k : G}
    (hu : ∀ (r : s.stabilizer (β z)) g, U (r.val*g) = d.joint t (β z) r (U g))
    (hg : howeAction (1,s.rep g⁻¹) (β z) = β y)
    (hk : howeAction (1,s.rep k) (β z) = β y)
    {j : M} (hj : (multiple M (point (P.momentRight Q (β z))).asIdeal).mkQ j = U k⁻¹) :
    (multiple M (point (P.momentRight Q (β z))).asIdeal).mkQ (d.twist g (d.twist k j)) =
      U g := by
  have hl : g*k ∈ s.stabilizer (β z) := by
    intro w
    have he : s.rep k (β z w) = s.rep g⁻¹ (β z w) := DFunLike.congr_fun (hk.trans hg.symm) w
    rw [map_mul,mul_apply_eq_comp,he,map_inv]
    exact (s.rep g).apply_symm_apply _
  have h := hu ⟨g*k,hl⟩ k⁻¹
  rw [mul_inv_cancel_right,← hj,d.joint_mk] at h
  rw [← mul_apply_eq_comp,← map_mul,d.twist_apply,LinearMap.map_smul_of_tower]
  exact h.symm

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem lifts_top [FiniteDimensional ℂ (Fibre M (P.momentRight Q (β z)))]
    (c : Polarized P Q xs α β) (ha : d.Algebraic) (hx : HasColumns x xs)
    (hz : z ∈ points P Q xs β x)
    (hu : ∀ e : Dual ℂ (Fibre M (P.momentRight Q (β z))), (fun g ↦ e (U g)) ∈ matrixPolynomials s)
    (hv : ∀ (r : s.stabilizer (β z)) g, U (r.val*g) = d.joint t (β z) r (U g)) :
    lifts (β := β) (z := z) d (points P Q xs β x) U = ⊤ := by
  apply empty_ideal
  intro y
  by_cases hy : y ∈ points P Q xs β x
  · obtain ⟨l,hL,hl⟩ := c.local_section s hx hz hy
    obtain ⟨j,hj,e,he,F,hF,h⟩ := local_lift ha hl hu
    refine ⟨e,⟨F,hF,?_⟩,by rwa [aeval_eq_eval]⟩
    intro w hw g hg
    rw [h w hw,map_smul,LinearMap.map_smul_of_tower,lift_eq hv hg (hL w hw) (hj _)]
  have hZ := Infinitesimal.joint_locus c.dual c.onto c.adj c.regular hx
  change y ∉ Infinitesimal.jointFibre P Q β x xs at hy
  rw [← hZ,mem_zeroLocus_iff] at hy
  push Not at hy
  obtain ⟨e,he,hh⟩ := hy
  refine ⟨e,⟨_,Expression.constant 0,?_⟩,hh⟩
  intro w hw g _
  change w ∈ Infinitesimal.jointFibre P Q β x xs at hw
  rw [← hZ] at hw
  rw [map_zero,map_zero,← aeval_eq_eval,mem_zeroLocus_iff.mp hw _ he,zero_smul]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
