import CombUnipotent.Analysis.IntegralPolarSections
import CombUnipotent.Analysis.IntegralPolarQuotient

/-! # Patching conjugated projections over the closed regular fibre -/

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

open Regular
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {D : G →* Module.End ℂ E}
  {U : Submodule ℂ E}

def retractions (U : Submodule ℂ E) (D : G →* Module.End ℂ E)
    (Z : Set (ι → ℂ)) (s : Cover G Q)
    (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)) (z : ι → ℂ) : Ideal (MvPolynomial ι ℂ) where
  carrier := {d | ∃ F, Expression F ∧ ∀ y ∈ Z, ∀ g : G,
    howeAction (1,s.rep g⁻¹) (β z) = β y →
    (∀ v, conjugation D g (F y) v ∈ U) ∧ (∀ v ∈ U, conjugation D g (F y) v = eval y d • v)}
  zero_mem' := ⟨_,Expression.constant 0,by simp⟩
  add_mem' := by
    rintro d e ⟨F,hF,h⟩ ⟨R,hR,hr⟩
    refine ⟨_,hF.add hR,fun y hy g hg ↦ ?_⟩
    obtain ⟨hm,hi⟩ := h y hy g hg
    obtain ⟨hn,hj⟩ := hr y hy g hg
    rw [map_add,map_add]
    exact ⟨fun v ↦ U.add_mem (hm v) (hn v),fun v hv ↦ by
      rw [LinearMap.add_apply,hi v hv,hj v hv,add_smul]⟩
  smul_mem' := by
    rintro d e ⟨F,hF,h⟩
    refine ⟨_,Expression.smul ⟨d,fun _ ↦ rfl⟩ hF,fun y hy g hg ↦ ?_⟩
    obtain ⟨hm,hi⟩ := h y hy g hg
    rw [map_smul,smul_eq_mul,map_mul]
    exact ⟨fun v ↦ U.smul_mem _ (hm v),fun v hv ↦ by
      rw [LinearMap.smul_apply,hi v hv,mul_smul]⟩

omit [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
omit [Fintype ι] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
theorem cycle {y : ι → ℂ} {h : G}
    (hg : howeAction (1,s.rep g⁻¹) (β z) = β y)
    (hh : howeAction (1,s.rep h) (β z) = β y) : g*h ∈ s.stabilizer (β z) := by
  intro w
  have he : s.rep h (β z w) = s.rep g⁻¹ (β z w) := DFunLike.congr_fun (hh.trans hg.symm) w
  rw [map_mul,mul_apply_eq_comp,he,map_inv]
  exact (s.rep g).apply_symm_apply _

variable [FiniteDimensional ℂ E]

omit [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] in
theorem retractions_top (c : Polarized P Q xs α β) (hx : HasColumns x xs)
    (hz : z ∈ points P Q xs β x) (hd : OrbitFibre.Algebraic s D)
    (hu : Invariant (D.comp (s.stabilizer (β z)).subtype) U) :
    retractions U D (points P Q xs β x) s β z = ⊤ := by
  apply empty_ideal
  intro y
  by_cases hy : y ∈ points P Q xs β x
  · obtain ⟨l,hL,hl⟩ := c.local_section s hx hz hy
    obtain ⟨p,hp⟩ := Retraction.exists U
    have ht : Local (points P Q xs β x) y (fun w ↦ conjugation D (l w) p) := by
      obtain ⟨R,hR,hr⟩ := hd.matrix
      have h (w : (ι → ℂ) → G)
          (hw : Local (points P Q xs β x) y (fun r ↦ (s.rep (w r)).toLinearMap)) :
          Local (points P Q xs β x) y (fun r ↦ D (w r)) := by
        simpa only [hr] using Local.compose (fun r ↦ Infinitesimal.point (s.rep (w r)).toLinearMap)
          (Z := points P Q xs β x) (x := y) (fun i ↦ hw.post i) hR
      exact Local.pair (LinearMap.llcomp ℂ E E E) (h l hl)
        (Local.pair (LinearMap.llcomp ℂ E E E) (Expression.constant p).local
          (h (fun r ↦ (l r)⁻¹) hl.inverse))
    obtain ⟨e,he,F,hF,h⟩ := ht
    refine ⟨e,⟨F,hF,?_⟩,by rwa [aeval_eq_eval]⟩
    intro w hw g hg
    have hc : Retraction U (conjugation D (g * l w) p) :=
      hp.conjugate (D := D) (i := (s.stabilizer (β z)).subtype) hu
        ⟨g*l w,cycle hg (hL w hw)⟩
    rw [h w hw,map_smul,← conjugation_mul]
    exact ⟨fun v ↦ U.smul_mem _ (hc.1 _),fun v hv ↦ by rw [LinearMap.smul_apply,hc.2 v hv]⟩
  have hZ := Infinitesimal.joint_locus c.dual c.onto c.adj c.regular hx
  rw [points,← hZ,mem_zeroLocus_iff] at hy
  push Not at hy
  obtain ⟨e,he,hh⟩ := hy
  refine ⟨e,⟨_,Expression.constant 0,?_⟩,hh⟩
  intro w hw g _
  rw [points,← hZ] at hw
  rw [← aeval_eq_eval,mem_zeroLocus_iff.mp hw _ he]; simp

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
