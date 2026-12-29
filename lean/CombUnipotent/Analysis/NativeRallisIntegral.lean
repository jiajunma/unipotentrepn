import CombUnipotent.Analysis.NativeRallisFull
import CombUnipotent.Analysis.NativeRallisPlane
import CombUnipotent.Analysis.NativePositive
import CombUnipotent.Analysis.StarExactDouble
import CombUnipotent.Analysis.StarExactIrreducible

/-!
# The actual projection in corrected JAMS Lemma 7.10

The two quotient maps are compared on every vector, for the Haar measure on
the matrix source and the normalized oscillator used in the reverse order of
integration. The proof uses compact admissibility of the full quotient.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
open Theory Theory.GoodIntegral MeasureTheory RootDensity ActualExtension
open Symplectic Symplectic.Two Heisenberg QuotientDual Sharp BMSZ.Analysis.SectionTen.Moment
open OscillatorChoice.Rallis
open OscillatorChoice.Rallis.OrdinaryPair (unit unit_pure)
attribute [local instance] Two.model_poly polynormable_quotient StarExact.full_t2

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable {S A U R : ClassicalGroup} {l m n k κ : ℕ}
  (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)
  (h : Appears S.sig A.sig U.sig k κ)
  {a b c} (I : d.ScalarIntegral p a b c)

include d h in
theorem scalar_overconvergent :
    Overconvergent R S.linearPart (unitRep S.linearPart) (LinearMap.mul ℂ ℂ) := by
  refine ⟨unitOrder _,?_,unit_bounded _⟩
  rw [(h.ambient d.signature).1]
  exact Positive.margin h.member

/-- The scalar integral gives the original Haar form, with no degree factor. -/
theorem scalar_formula (x y : Model n) :
    I.form (pureTensor 1 x) (pureTensor 1 y) = SiegelVacuum.average d h x y := by
  rw [I.formula,SiegelVacuum.formula,← d.linear_integral p 1 x y]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g ↦ ?_
  simp only [show coefficients (unitRep S.linearPart) (LinearMap.mul ℂ ℂ) g 1 1 = 1 from
    congrFun (unit_value S.linearPart) g,one_mul]

include h in
theorem scalar_positive :
    ∃ r : ℝ, 0 < r ∧ I.form (pureTensor 1 (SiegelVacuum.vector n))
      (pureTensor 1 (SiegelVacuum.vector n)) = r := by
  rw [d.scalar_formula p h I]
  exact SiegelVacuum.positive_average d h (OscillatorChoice.phases p)

private theorem scalar_pure (z : CompletedTensor ℂ (Model n)) :
    ∃ x : Model n, pureTensor (1 : ℂ) x = z := by
  refine ⟨unit (Model n) z,(unit (Model n)).injective ?_⟩
  rw [unit_pure,one_smul]

theorem scalar_ker_iff (x : Model n) :
    pureTensor 1 x ∈ I.form.ker ↔ x ∈ (SiegelVacuum.average d h).ker := by
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro hx
    ext y
    rw [← d.scalar_formula p h I,hx,LinearMap.zero_apply,LinearMap.zero_apply]
  intro hx
  ext w
  obtain ⟨y,rfl⟩ := scalar_pure w
  rw [d.scalar_formula p h I,hx,LinearMap.zero_apply,LinearMap.zero_apply]

variable (ha : Admissible R.dk R.native.K.subtype (residual d.ambient))

include h ha in
theorem scalar_kernel :
    I.form.ker = differences (d.linearOscillator p) (unitRep S.linearPart) := by
  let Ω := d.linearOscillator p
  let π := unitRep S.linearPart
  let t := fun g ↦ CompletedTensor.map (π g) (Symplectic.source Ω g)
  have hi := StarExact.map_relations (a := Symplectic.source Ω) (b := t)
    (CompletedTensor.fixedLeft (1 : ℂ)) (by
      intro g x
      rw [CompletedTensor.fixedLeft_apply,CompletedTensor.fixedLeft_apply]
      unfold t
      rw [CompletedTensor.map_pure]
      rfl)
  have := S.linearPart.right
  obtain ⟨f,_,_,hf,_⟩ := project_input Ω I
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨x,rfl⟩ := scalar_pure z
    rw [d.scalar_ker_iff p h I,Orbital.exact_kernel h (OscillatorChoice.phases p)
      (Classical.choice (d.rallis_plane h)) ha,← d.scalar_relations p] at hz
    have hh : CompletedTensor.fixedLeft (1 : ℂ) x ∈ relations t := hi hz
    rw [CompletedTensor.fixedLeft_apply] at hh
    exact hh
  intro z hz
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change I.form.ker.mkQ z = 0
  rw [← hf,show (differences Ω π).mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz,
    map_zero]

include h ha in
/-- The canonical projection of Proposition 6.12 is a topological isomorphism. -/
theorem scalar_isomorphism :
    let Ω := d.linearOscillator p
    let π := unitRep S.linearPart
    ∃ e : (CompletedTensor ℂ (Model n) ⧸ differences Ω π) ≃L[ℂ]
        (CompletedTensor ℂ (Model n) ⧸ I.form.ker),
      (∀ z, e ((differences Ω π).mkQ z) = I.form.ker.mkQ z) ∧
      ∀ g z, e (Symplectic.full Ω π g z) = (Symplectic.target Ω).onQuotient I g (e z) := by
  let Ω := d.linearOscillator p
  let π := unitRep S.linearPart
  have := S.linearPart.right
  obtain ⟨f,hf,_,he,hi⟩ := project_input Ω I
  have hj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := (differences Ω π).mkQ_surjective z
    rw [he] at hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((d.scalar_kernel p h I ha) ▸ (Submodule.Quotient.mk_eq_zero _).mp hz)
  let e := LinearEquiv.ofBijective f.toLinearMap ⟨hj,hf.surjective⟩
  have hc : Continuous e.symm := hf.continuous_iff.mpr (by
    change Continuous (e.symm ∘ e)
    simp only [Function.comp_def,e.symm_apply_apply]
    exact continuous_id)
  exact ⟨⟨e,f.continuous,hc⟩,he,hi⟩

include h ha in
/-- Identify the same integral quotient directly with the summand in (7.21). -/
theorem scalar_summand :
    ∃ e : Space d.ambient ≃L[ℂ] (CompletedTensor ℂ (Model n) ⧸ I.form.ker),
      (∀ x, e ((relations (Symplectic.source d.ambient)).mkQ x) =
        I.form.ker.mkQ (pureTensor 1 x)) ∧
      ∀ g z, e (residual d.ambient g z) =
        (Symplectic.target (d.linearOscillator p)).onQuotient I g (e z) := by
  let Ω := d.linearOscillator p
  let t := (unit (Model n)).symm
  let q := I.form.ker.mkQL.comp t.toContinuousLinearMap
  have hq (x : Model n) : q x = I.form.ker.mkQ (pureTensor 1 x) :=
    congrArg I.form.ker.mkQ (CompletedTensor.fixedLeft_apply _ _)
  have hs : StarExact.Stage (Symplectic.source d.ambient) (Symplectic.target d.ambient).act
      q ((Symplectic.target Ω).onQuotient I) := by
    refine ⟨I.form.ker.mkQ_surjective.comp t.surjective,
      I.form.ker.isOpenMap_mkQ.comp t.isOpenMap,?_,?_⟩
    · ext x
      rw [LinearMap.mem_ker,← Orbital.exact_kernel h (OscillatorChoice.phases p)
        (Classical.choice (d.rallis_plane h)) ha,← d.scalar_ker_iff p h I]
      change q x = 0 ↔ _
      rw [hq]
      exact Submodule.Quotient.mk_eq_zero I.form.ker
    intro g x
    rw [hq,hq,Positive.Target.onQuotient_mk,Positive.Target.onTensor_pure]
    have he : (Symplectic.target Ω).act g x = (Symplectic.target d.ambient).act g x := by
      simpa only [map_one] using! d.linear_op p g 1 x
    rw [he]
  obtain ⟨e,he,hi⟩ := hs.iso (Symplectic.commutes d.ambient)
  refine ⟨e,fun x ↦ (he x).trans (hq x),fun g z ↦ ?_⟩
  obtain ⟨x,rfl⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective z
  exact hi g _

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Diagram
