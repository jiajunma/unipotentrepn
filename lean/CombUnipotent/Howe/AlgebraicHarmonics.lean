import CombUnipotent.Howe.AlgebraicComparison
import CombUnipotent.Howe.AlgebraicFirst

/-!
# Algebraic joint harmonics on the polynomial oscillator

There is one compact complement relative to any joint submodule
containing the smaller degrees. The two triangular identities imply
first occurrence and commutation there. Compact cyclicity on that
finite complement starts the induction in each direction.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

open Orbits Howe

attribute [local instance] testTopology testAdd

variable (Z : Model s t α β b)

theorem generates_slot {K : Type} [Group K] {π : K →* End ℂ (Pol ι)}
    {D U : Submodule ℂ (Pol ι)} (h : InvariantUnder (weakAction π) D) (v : D)
    (hg : ∀ n, h.Generates v (Slot ι n) U) : Orbits.Generates π D v.val U := by
  intro n T he ht
  exact hg n (T.comp D.subtype) (fun k x ↦ he k x.val x.prop) (fun x ↦ ht x.val x.prop)

set_option maxHeartbeats 900000 in
theorem algebraic_harmonics (hs : ClassicalCover s) (ht : ClassicalCover t) :
    Z.AlgebraicHarmonics := by
  obtain ⟨_,_,_,_,_,cs⟩ := hs.topology
  obtain ⟨_,_,_,_,_,ct⟩ := ht.topology
  have sr : Tested (weakAction Z.sourceReal) := (Z.source_rational hs).local_action cs
  have tr : Tested (weakAction Z.targetReal) := (Z.polynomial_rational ht).local_action ct
  have hd (n : ℕ) : FiniteDimensional ℂ (Slot ι n) := by
    apply Submodule.finiteDimensional_of_le (S₂ := MvPolynomial.restrictTotalDegree ι ℂ n)
    intro p hp
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      (show MvPolynomial.IsHomogeneous p n from hp).totalDegree_le
  obtain ⟨Y,f,g,F,G⟩ := Z.algebraic_grade_model hs ht cs ct
  have gs := P.postHowe_invariants Q Z.chart.dual
  have gt := P.preHowe_invariants Q Z.chart.dual
  intro d L ha hb he
  have : FiniteDimensional ℂ (Slot ι d) := hd d
  have sa := Z.source_stable ha
  have sb := Z.target_stable hb
  obtain ⟨J,js,jt⟩ := joint_lowest sr tr (fun k l p ↦ b.commute l.val k.val p)
    (Z.source_slots d) (Z.target_slots d) sa sb
  have := Submodule.finiteDimensional_of_le J.inside
  have hs' := J.algebraic_first sr js hd f (F L hb) gs he
  have ht' := J.algebraic_first tr jt hd g (G L ha) gt he
  have e := J.commuting sb sa ht' hs' g f gt gs
    (fun _ _ u w ↦ P.phases_commute Q Z.chart.dual u w)
  refine ⟨J,js,jt,fun v U hl hv ↦ ⟨fun hu ↦ ?_,fun hu ↦ ?_⟩⟩
  · exact generates_slot js v (J.algebraic_generate sa hs' f (F U hu) gs v hl
      (cyclic tr js jt e.symm (Z.target_stable hu) v hv))
  exact generates_slot jt v (J.algebraic_generate sb ht' g (G U hu) gt v hl
    (cyclic sr jt js e (Z.source_stable hu) v hv))

end BMSZ.AC.Model
