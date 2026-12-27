import CombUnipotent.Analysis.IntegralFockWeylPaths
import CombUnipotent.Analysis.IntegralFockDirections

/-! # Pre-quotient compatibility from real Weyl differentiation and the compact vacuum -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Fock Heisenberg Symplectic Fock.Schrodinger
open scoped Classical

variable {V W G H ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : PolarOrbit.Cover G Q} {t : PolarOrbit.Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {l : ℕ} {hd : P.IsHoweDual Q}
  {D : Adapted (P.howeSpace Q hd) l} {R : Fock.Oscillator P Q β}
  {φ : Pol ι →ₗ[ℂ] Model l}

variable {X K L I J G' H' : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [Group K] [Group L] [Fintype I] [Fintype J] [Group G'] [Group H']
  {F : Layers V X} {Y : Paths V H' I} {Y' : Paths W G' J} {i : K →* H'}
  {j : L →* G'} {r : H' →* (X →L[ℂ] X)} {k : K → G} {τ : L → H}
  {hF : Layers.Good Y i r F}

variable [TopologicalSpace G'] [TopologicalSpace H'] [IsTopologicalAddGroup X]
  {A : Heisenberg.Oscillator (G' × H') l}
  {σ : G' →* P.realGroup} {η : H' →* Q.realGroup}

/-- The two covering maps on the original real compact groups and
the two vacuum characters in the given Schrödinger representation. -/
structure CompactAgreement (A : Heisenberg.Oscillator (G' × H') l)
    (s : PolarOrbit.Cover G Q) (t : PolarOrbit.Cover H P)
    (σ : G' →* P.realGroup) (η : H' →* Q.realGroup)
    (i : K →* H') (j : L →* G') (k : K → G) (τ : L → H) : Prop where
  src : ∀ z, (η (i z)).val = s.rep (k z)
  tgt : ∀ z, (σ (j z)).val = t.rep (τ z)
  src_vac : ∀ z, (A.atPoint (1,i z)).op (Vacuum.vector l) = s.vacuum (k z) • Vacuum.vector l
  tgt_vac : ∀ z, (A.atPoint (j z,1)).op (Vacuum.vector l) = t.vacuum (τ z) • Vacuum.vector l

include U in
theorem witness (C : Fock.Chart P Q α β) (ho : LinearMap.range β = P.polarization Q)
    (hα : algebraMap (Poly V) (MvPolynomial ι ℂ) = pullback α β)
    (hβ : algebraMap (Poly W) (MvPolynomial ι ℂ) = pullback β α)
    (hF : Layers.Good Y i r F)
    (D : Adapted (P.howeSpace Q C.dual) l)
    (hA : Symplectic.Implements D σ η A)
    (hc : CompactAgreement A s t σ η i j k τ)
    (hs : WeylAlong D Y (Symplectic.source A) (fun u ↦ lie 0 (traceDirection Q u).val))
    (ht : WeylAlong D Y' (Symplectic.target A).act (fun u ↦ lie (traceDirection P u).val 0)) :
    ∃ (B : Fock.Joint F ι (Coordinate V) K) (M : Fock.Representation hF B (b.along k))
      (φ : Pol ι →ₗ[ℂ] Model l), Function.Injective φ ∧ φ 1 = Vacuum.vector l ∧
      Fock.Analytic.Match A M Y' j τ φ := by
  obtain ⟨R⟩ := Fock.Oscillator.exists_oscillator C
  obtain ⟨φ,hφi,hφd,h1,hφ⟩ := embedding D R (LinearMap.ker_eq_bot.mpr C.injective) ho
  let M := U.traceData R C.dual ho (of_pullback α β hα) k hF
  refine ⟨U.traceJoint R C.dual k hF,M.representation C ho hα hβ,
    φ,hφi,h1,hφd,⟨?_,?_⟩,?_,?_,?_⟩
  · intro z p x
    obtain ⟨E,hE⟩ := hF.differential
    change (φ (R.derived C.dual 0 (traceDirection Q z).val p),F.act z x.val) ∈ _
    rw [Fock.Oscillator.realize_derived hφ,← hE]
    exact hs.source E z (φ p) x.val
  · exact fun z p ↦ U.linearize_source (LinearMap.ker_eq_bot.mpr C.injective) ho h1 hφ hA
      (hc.src z) (hc.src_vac z) p
  · exact fun z p ↦ U.linearize_target (LinearMap.ker_eq_bot.mpr C.injective) ho h1 hφ hA
      (of_pullback α β hα) (hc.tgt z) (hc.tgt_vac z) p
  · apply smooth_action ht.diff
    intro z x y v
    rw [ht.add,map_mul,mul_apply_eq_comp]
  intro u p L
  rw [M.target_eq]
  change L (φ (R.derived C.dual (traceDirection P u).val 0 p)) = _
  rw [Fock.Oscillator.realize_derived hφ]
  exact ht.combine u (φ p) L

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
