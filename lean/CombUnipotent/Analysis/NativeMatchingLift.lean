import CombUnipotent.Analysis.NativeMatchingExtension

/-! # Invariance of the extended form on the prescribed quotient -/

noncomputable section
namespace BMSZ.Analysis.Positive.Matching
open MeasureTheory Heisenberg Heisenberg.TensorIdentification CompletedTensor

variable {G H : Type} [Group G] [Group H] [TopologicalSpace H] [TopologicalSpace G]
  [MeasurableSpace G] {dg : Measure G} {l : ℕ} {O : Oscillator (H × G) l}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : G →* (E →L[ℂ] E)} {σ : G →* (V →L[ℂ] V)} {J : Pairing E V} {F : Form E}
  (b : QuotientDual.Paired π σ J) (U : UnitaryForm (fun g ↦ π g) F)
  {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))} {c : ℝ}
  (I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g)) p q c)

theorem descend_lift (hd : DenseRange (first F J)) (hj : DenseRange (second F J))
    (h : PureMajorant J F (conjugation (l := l)) I.form)
    (hpos : OscillatorLift O (action b U) (second F J) (pull b U I)) :
    ∃ K, UnitaryForm (fun t ↦ (Symplectic.target O).onQuotient I t) K ∧ ∀ u v,
      K (I.form.ker.mkQ (tensor F J (Model l) u)) (I.form.ker.mkQ (tensor F J (Model l) v)) =
        I.form (tensor F J (Model l) v) (conjMap (second F J) conjugation u) := by
  obtain ⟨B,hB,he,_⟩ := hpos.form
  let T := Symplectic.target O
  let R := pull b U I
  refine h.descend I.continuous_form (first_injective b) hd hj conjugation_dense hB
    R.form.ker.mkQL (fun u v ↦ (he u v).trans (pull_form b U I v _))
    (T.onTensor E) _ (fun t x ↦ rfl) ?_
  intro t u
  refine ⟨T.onTensor (domain F J) t u, ?_, rfl⟩
  let L := tensor F J (Model l)
  have ha : (T.onTensor E t).comp L = L.comp (T.onTensor (domain F J) t) := by
    apply CompletedTensor.ext
    intro x y
    simp only [L,ContinuousLinearMap.comp_apply,tensor_pure,Target.onTensor_pure]
  exact DFunLike.congr_fun ha u

end BMSZ.Analysis.Positive.Matching
