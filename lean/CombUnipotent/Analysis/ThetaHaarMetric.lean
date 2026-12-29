import CombUnipotent.Analysis.ThetaDiagonal

/-!
# Uniqueness and Haar scaling of the integral metric

Normalization on pure tensors with compact finite first source
vector fixes the Hermitian form on the original quotient. Changing
the smooth dual leaves this formula unchanged.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory Measure QuotientDual Symplectic Heisenberg
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {S A : ClassicalGroup}
  {E V W : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {τ : A.G →* (W →L[ℂ] W)}
  {J : Pairing E V} {J' : Pairing E W}

open BMSZ.Analysis.Positive RootDensity Symplectic.Two ActualMargins
open Heisenberg.TensorIdentification

theorem compare_tensor_forms {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [AddCommGroup Y] [Module ℂ Y]
    [TopologicalSpace Y] [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    (f : CompletedTensor E X →L[ℂ] Y) (g : CompletedTensor E X →L[ℂ] Z)
    (B : Form Y) (C : Form Z) (c : ℝ)
    (hb : Continuous fun z : Y × Y ↦ B z.1 z.2)
    (hc : Continuous fun z : Z × Z ↦ C z.1 z.2) {U : Set E} (hd : Dense U)
    (h : ∀ x ∈ U, ∀ y v w, C (g (pureTensor x v)) (g (pureTensor y w)) =
      c • B (f (pureTensor x v)) (f (pureTensor y w))) (z t : CompletedTensor E X) :
    C (g z) (g t) = c • B (f z) (f t) := by
  have ht (u : CompletedTensor E X) (hu : ∀ y w,
      C (g u) (g (pureTensor y w)) = c • B (f u) (f (pureTensor y w))) :
      C (g u) (g t) = c • B (f u) (f t) := by
    refine CompletedTensor.induct (P := fun x ↦ C (g u) (g x) = c • B (f u) (f x)) t (isClosed_eq
      (hc.comp (continuous_const.prodMk g.continuous))
      ((hb.comp (continuous_const.prodMk f.continuous)).const_smul c)) hu ?_
    intro r s hr hs
    rw [map_add,map_add,map_add,map_add,hr,hs,smul_add]
  refine CompletedTensor.induct (P := fun x ↦ C (g x) (g t) = c • B (f x) (f t)) z
    (isClosed_eq (hc.comp (g.continuous.prodMk continuous_const))
    ((hb.comp (f.continuous.prodMk continuous_const)).const_smul c)) ?_ ?_
  · intro x v
    have hv : Continuous (fun y : E ↦ pureTensor y v) :=
      continuous_pureTensor.comp (continuous_id.prodMk continuous_const)
    have hL : IsClosed {a : E | C (g (pureTensor a v)) (g t) =
        c • B (f (pureTensor a v)) (f t)} :=
      isClosed_eq (hc.comp ((g.continuous.comp hv).prodMk continuous_const))
        ((hb.comp ((f.continuous.comp hv).prodMk continuous_const)).const_smul c)
    exact closure_minimal (fun a ha ↦ ht (pureTensor a v) (fun y w ↦ h a ha y v w)) hL (hd x)
  intro r s hr hs
  rw [map_add,map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hr,hs,smul_add]

namespace SchrödingerPair

variable {P : SchrödingerPair S A}
  {dg dg' : Measure A.G} [dg.IsHaarMeasure] [dg'.IsHaarMeasure]
  {p p' : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))}
  {q' : Seminorm ℂ (CompletedTensor W (Model P.dim))} {c c' : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (I' : MatrixIntegral dg' (coefficients π J') (fun g ↦ P.ω.coeff (1,g)) p' q' c')
  (b : Contragredient P.source π σ J) (b' : Contragredient P.source π τ J')

variable {F : Form E}

include b b' in
theorem integral_metric_scale
    {K : Form (CompletedTensor E (Model P.dim) ⧸ I.form.ker)}
    {K' : Form (CompletedTensor E (Model P.dim) ⧸ I'.form.ker)}
    (hk : UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I t) K)
    (hk' : UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I' t) K')
    (h : ∀ x, FiniteOrbit A.native.K.subtype π x → ∀ y u v,
      K (I.form.ker.mkQ (pureTensor x u)) (I.form.ker.mkQ (pureTensor y v)) =
        ∫ g, F x (π g y) * P.ω.coeff (1,g) v (bar u) ∂dg)
    (h' : ∀ x, FiniteOrbit A.native.K.subtype π x → ∀ y u v,
      K' (I'.form.ker.mkQ (pureTensor x u)) (I'.form.ker.mkQ (pureTensor y v)) =
        ∫ g, F x (π g y) * P.ω.coeff (1,g) v (bar u) ∂dg') :
    ∃ e : (CompletedTensor E (Model P.dim) ⧸ I.form.ker) ≃L[ℂ]
        (CompletedTensor E (Model P.dim) ⧸ I'.form.ker),
      (∀ z, e (I.form.ker.mkQ z) = I'.form.ker.mkQ z) ∧
      (∀ g z, e ((Symplectic.target P.ω).onQuotient I g z) =
        (Symplectic.target P.ω).onQuotient I' g (e z)) ∧
      ∀ z w, K' (e z) (e w) = (haarScalarFactor dg' dg : ℝ) • K z w := by
  obtain ⟨e,⟨he,ht⟩,_⟩ := integral_equiv I I' b b'
  refine ⟨e,he,ht,?_⟩
  intro z w
  obtain ⟨r,rfl⟩ := I.form.ker.mkQ_surjective z
  obtain ⟨s,rfl⟩ := I.form.ker.mkQ_surjective w
  rw [he,he]
  refine compare_tensor_forms I.form.ker.mkQL I'.form.ker.mkQL K K' _ hk.continuous
    hk'.continuous b.left.toSmoothModerate.compact_dense ?_ r s
  intro x hx y u v
  refine (h' x hx y u v).trans (Eq.trans ?_ (congrArg (fun a : ℂ ↦
    (haarScalarFactor dg' dg : ℝ) • a) (h x hx y u v).symm))
  have := A.native.localG
  conv_lhs => rw [isMulLeftInvariant_eq_smul dg' dg,integral_smul_nnreal_measure,NNReal.smul_def]

variable [Nontrivial E] (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))
  (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
  (ho : Overconvergent S A π J) (h : UnitaryForm (fun g ↦ π g) F)

include b b' s hs ho h in
theorem integral_metric_unique :
    ∃! K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I' t) K ∧
      ∀ x, FiniteOrbit A.native.K.subtype π x → ∀ y u v,
        K (I'.form.ker.mkQ (pureTensor x u)) (I'.form.ker.mkQ (pureTensor y v)) =
          ∫ g, F x (π g y) * P.ω.coeff (1,g) v (bar u) ∂dg' := by
  obtain ⟨K,hK,he⟩ := integral_change_evaluation I' b b' s hs ho h
  refine ⟨K,⟨hK,he⟩,?_⟩
  rintro L ⟨hL,hl⟩
  refine LinearMap.ext fun z ↦ LinearMap.ext fun w ↦ ?_
  obtain ⟨u,rfl⟩ := I'.form.ker.mkQ_surjective z
  obtain ⟨v,rfl⟩ := I'.form.ker.mkQ_surjective w
  have hr := compare_tensor_forms I'.form.ker.mkQL I'.form.ker.mkQL K L 1 hK.continuous
    hL.continuous b.left.toSmoothModerate.compact_dense (fun x hx y r t ↦ by
      rw [one_smul]
      exact (hl x hx y r t).trans (he x hx y r t).symm) u v
  rw [one_smul] at hr
  exact hr

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
