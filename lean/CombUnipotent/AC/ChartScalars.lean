import CombUnipotent.AC.Full
import CombUnipotent.Analysis.IntegralCompactMoves

/-! # Full coordinates and their moment scalars -/

namespace BMSZ.AC.FullChart
open BMSZ Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open scoped Classical
open MvPolynomial

theorem coordinates {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {P : ClassicalSpace W} {Q : ClassicalSpace V} [FiniteDimensional ℂ V]
    (hd : P.IsHoweDual Q) :
  ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W))
        (β : (Fin d → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)),
        Chart P Q α β ∧ LinearMap.range β = P.polarization Q :=
  by
    classical
    let U := P.polarization Q
    let e := (finBasis ℂ U).equivFun.symm
    let b := U.subtype.comp e.toLinearMap
    refine ⟨finrank ℂ U, (P.bilAdjoint Q).comp b, b, ?_, ?_⟩
    · refine ⟨hd, fun z => (e z).property, U.subtype_injective.comp e.injective, ?_⟩
      intro z
      rfl
    · change LinearMap.range (U.subtype.comp e.toLinearMap) = U
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective,
        Submodule.map_top, Submodule.range_subtype]

theorem substitution {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {P : ClassicalSpace W} {Q : ClassicalSpace V}
    {ι : Type} {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    (C : Chart P Q α β) (ho : LinearMap.range β = P.polarization Q)
    {u : W ≃ₗ[ℂ] W} {v : V ≃ₗ[ℂ] V} (hu : u ∈ P.complexK) (hv : v ∈ Q.complexK) :
  ∃! q : Module.End ℂ (ι → ℂ), ∀ z, β (q z) = howeAction (u,v) (β z) :=
  by
    let e := LinearEquiv.ofInjective β C.injective
    let w := (howeAction (u, v)).toLinearMap.comp β
    have hw : ∀ z, w z ∈ LinearMap.range β := by
      intro z
      rw [ho]
      exact (P.howeAction_mem_polarization_iff Q hu hv (β z)).mpr (C.polarized z)
    let q := e.symm.toLinearMap.comp (w.codRestrict _ hw)
    have hq : ∀ z, β (q z) = howeAction (u, v) (β z) := by
      intro z
      exact congrArg Subtype.val (e.apply_symm_apply ⟨w z, hw z⟩)
    refine ⟨q, hq, ?_⟩
    intro q' hq'
    apply LinearMap.ext
    intro z
    apply C.injective
    exact (hq' z).trans (hq z).symm

theorem pull_unique {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {P : ClassicalSpace W} {Q : ClassicalSpace V}
    {ι : Type} {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    (C : Chart P Q α β) {u : W ≃ₗ[ℂ] W} {v : V ≃ₗ[ℂ] V}
    {q r : Module.End ℂ (ι → ℂ)}
    (hq : ∀ z, β (q z) = howeAction (u,v) (β z))
    (hr : ∀ z, β (r z) = howeAction (u,v) (β z))
    {A B : Pol ι → Pol ι} {c : ℂ} (ha : Pull A q c) (hb : Pull B r c) :
  A = B :=
  by
    funext p
    apply MvPolynomial.funext
    intro z
    have hz : q z = r z := C.injective ((hq z).trans (hr z).symm)
    rw [ha z p, hb z p, hz]

theorem source_scalars {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {P : ClassicalSpace W} {Q : ClassicalSpace V}
    {ι : Type} {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    (C : Chart P Q α β) [Fintype ι] [FiniteDimensional ℂ V]
    {u : W ≃ₗ[ℂ] W} (hu : u ∈ P.complexK)
    {q : Module.End ℂ (ι → ℂ)} (hq : ∀ z, β (q z) = howeAction (u,1) (β z))
    {B : Pol ι → Pol ι} {d : ℂ} (hb : Pull B q d)
    [Algebra (Poly V) (Pol ι)] (hs : algebraMap (Poly V) (Pol ι) = pullback α β)
    (r : Poly V) (p : Pol ι) :
  B (r • p) = r • B p :=
  by
    have he (z : ι → ℂ) : eval z (algebraMap (Poly V) (Pol ι) r) = ev (P.momentRight Q (β z)) r := by
      rw [hs, ← aeval_eq_eval, pullback_eval, C.adj z]
      rfl
    apply MvPolynomial.funext
    intro z
    rw [hb z (r • p)]
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul]
    rw [hb z p, he (q z), he z, hq,
      P.momentRight_howeAction Q hu.1 Q.isometryGroup.one_mem (β z)]
    exact mul_left_comm _ _ _

theorem target_scalars {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {P : ClassicalSpace W} {Q : ClassicalSpace V}
    {ι : Type} {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
    (C : Chart P Q α β) [Fintype ι] [FiniteDimensional ℂ V]
    {u : W ≃ₗ[ℂ] W} (hu : u ∈ P.complexK)
    {q : Module.End ℂ (ι → ℂ)} (hq : ∀ z, β (q z) = howeAction (u,1) (β z))
    {B : Pol ι → Pol ι} {d : ℂ} (hb : Pull B q d)
    [Algebra (Poly W) (Pol ι)] (ht : algebraMap (Poly W) (Pol ι) = pullback β α)
    (r : Poly W) (p : Pol ι) :
  B (r • p) = rename (conjugate u) r • B p :=
  by
    have he (a : Poly W) (z : ι → ℂ) :
        eval z (algebraMap (Poly W) (Pol ι) a) = ev (P.momentLeft Q (β z)) a := by
      rw [ht, ← MvPolynomial.aeval_eq_eval, pullback_eval, C.adj]
      rfl
    apply MvPolynomial.funext
    intro z
    rw [hb, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, hb, he, he,
      conjugate_eval, hq, P.momentLeft_howeAction Q hu.1 Q.isometryGroup.one_mem,
      mul_left_comm]

end BMSZ.AC.FullChart
