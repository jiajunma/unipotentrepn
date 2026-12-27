import CombUnipotent.Analysis.IntegralCompactLift

/-! # Polynomial actions in a polarization chart -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.Native
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit

variable {G H ι V W : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {xs : DualPart}

def twist [Fintype ι] (q : Module.End ℂ (ι → ℂ)) (d : ℂ) (p : Fock.Pol ι) : Fock.Pol ι :=
  C d * aeval (Fock.variablePull q) p

theorem pull_twist [Fintype ι] (q : Module.End ℂ (ι → ℂ)) (d : ℂ) : Pull (twist q d) q d :=
  fun z p ↦ by rw [twist,map_mul,eval_C,Fock.pull_eval]

variable [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [FiniteDimensional ℂ W] [Fintype ι]
  (c : Polarized P Q xs α β) (s : Cover G Q) (t : Cover H P)

theorem change_exists {u : W ≃ₗ[ℂ] W} {v : V ≃ₗ[ℂ] V}
    (hu : u ∈ P.complexK) (hv : v ∈ Q.complexK) (c : Polarized P Q xs α β) :
    ∃ q : Module.End ℂ (ι → ℂ), ∀ z, β (q z) = howeAction (u,v) (β z) := by
  let e := LinearEquiv.ofInjective β (LinearMap.ker_eq_bot.mp c.injective)
  let w := (howeAction (u,v)).toLinearMap.comp β
  have hw (z : ι → ℂ) : w z ∈ LinearMap.range β := by
    rw [c.onto]
    exact (P.howeAction_mem_polarization_iff Q hu hv (β z)).mpr (by
      rw [← c.onto]
      exact LinearMap.mem_range_self β z)
  refine ⟨e.symm.toLinearMap.comp (w.codRestrict _ hw),fun z ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨w z, hw z⟩)

def act (g : G) : Fock.Pol ι → Fock.Pol ι :=
  twist (change_exists P.complexK.one_mem (s.compact g⁻¹) c).choose (s.vacuum g)

def shift (k : H) : Fock.Pol ι → Fock.Pol ι :=
  twist (change_exists (t.compact k⁻¹) Q.complexK.one_mem c).choose (t.vacuum k)

theorem source (g : G) :
    ∃ q : Module.End ℂ (ι → ℂ),
      (∀ z, β (q z) = howeAction (1,s.rep g⁻¹) (β z)) ∧ Pull (act c s g) q (s.vacuum g) :=
  ⟨_,(change_exists P.complexK.one_mem (s.compact g⁻¹) c).choose_spec,pull_twist _ _⟩

theorem target (k : H) :
    ∃ q : Module.End ℂ (ι → ℂ),
      (∀ z, β (q z) = howeAction (t.rep k⁻¹,1) (β z)) ∧ Pull (shift c t k) q (t.vacuum k) :=
  ⟨_,(change_exists (t.compact k⁻¹) Q.complexK.one_mem c).choose_spec,pull_twist _ _⟩

theorem commute (k : H) (g : G) (p : Fock.Pol ι) :
    shift c t k (act c s g p) = act c s g (shift c t k p) := by
  obtain ⟨u,hu,fu⟩ := source c s g
  obtain ⟨v,hv,fv⟩ := target c t k
  apply MvPolynomial.funext
  intro z
  have he : u (v z) = v (u z) := by
    apply LinearMap.ker_eq_bot.mp c.injective
    rw [hu,hv,hv,hu]
    rfl
  rw [fv,fu,fu,fv,he,mul_left_comm]

theorem shift_smul (k : H) (r : Poly V) (p : Fock.Pol ι) :
    shift c t k (r • p) = r • shift c t k p := by
  obtain ⟨w,hw,h⟩ := target c t k
  have he (z : ι → ℂ) :
      eval z (algebraMap (Poly V) (MvPolynomial ι ℂ) r) = ev (P.momentRight Q (β z)) r := by
    rw [c.source_map,← aeval_eq_eval,pullback_eval,c.adj]
    rfl
  apply MvPolynomial.funext
  intro z
  rw [h,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,h,he,he,hw,
    P.momentRight_howeAction Q (t.compact _).1 Q.isometryGroup.one_mem,mul_left_comm]
  rfl

theorem shift_semi (k : H) (r : Poly W) (p : Fock.Pol ι) :
    shift c t k (r • p) = rename (conjugate (t.rep k⁻¹)) r • shift c t k p := by
  obtain ⟨w,hw,h⟩ := target c t k
  have he (r : Poly W) (z : ι → ℂ) :
      eval z (algebraMap (Poly W) (MvPolynomial ι ℂ) r) = ev (P.momentLeft Q (β z)) r := by
    rw [c.target_map,← aeval_eq_eval,pullback_eval,c.adj]
    rfl
  apply MvPolynomial.funext
  intro z
  rw [h,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,h,he,he,conjugate_eval,hw,
    P.momentLeft_howeAction Q (t.compact _).1 Q.isometryGroup.one_mem,mul_left_comm]

def action : TargetMove (Poly V) (Poly W) H (act c s) where
  move k :=
    { toFun := shift c t k
      map_add' x y := by
        obtain ⟨_,_,h⟩ := target c t k
        apply MvPolynomial.funext
        intro z
        rw [h,map_add,map_add,h,h,mul_add]
      map_smul' := shift_smul c t k }
  semi k r := ⟨_,shift_semi c t k r⟩
  commute := commute c s t

theorem actions : PolynomialActions s t β (act c s) (action c s t) :=
  ⟨source c s,target c t⟩

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.Native
