import CombUnipotent.Analysis.NativeOpposite

/-! # The canonical open projection to the right quotient of (6.8) -/

noncomputable section
namespace BMSZ.Analysis.Symplectic

open MeasureTheory Heisenberg CompletedTensor QuotientDual
open SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {l : ℕ} {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [MeasurableSpace H] [MeasurableMul H]
  {dg : Measure H} [dg.IsMulLeftInvariant] (Ω : Oscillator (G × H) l)
  {π : H →* (E →L[ℂ] E)} {σ : H →* (V →L[ℂ] V)} {J : Pairing E V}
  {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun h ↦ Ω.coeff (1,h)) p q c)
  (b : QuotientDual.Paired π σ J)

include b
theorem right_diagonal (h : H) (z : CompletedTensor E (Model l)) (w : CompletedTensor V (Model l)) :
    I.form z (CompletedTensor.map (σ h) (Ω.atPoint (1,h)).dual w) = I.form z w := by
  apply I.right_invariant (fun k ↦ σ k) (fun k ↦ (Ω.atPoint (1,k)).dual) _ _ h z w
  · intro g k x u
    change J (π g x) (σ k u) = J (π (k⁻¹*g) x) u
    rw [b.adjoint, map_mul]
    rfl
  intro g k y v
  simpa using (Ω.move_right (1,k)⁻¹ (1,g) y v).symm

theorem opposite_relations :
    differences Ω (conjugateAction σ) ≤ I.form.flip.ker.comap oppositeTensor.toLinearEquiv.toLinearMap := by
  have hc : IsClosed (I.form.flip.ker : Set (CompletedTensor V (Model l))) :=
    Pairing.closed_kernel (I.continuous_form.comp continuous_swap)
  apply Submodule.topologicalClosure_minimal _ _ (hc.preimage oppositeTensor.continuous)
  rw [Submodule.span_le]
  rintro _ ⟨h, w, rfl⟩
  change oppositeTensor (CompletedTensor.map (conjugateAction σ h) (source Ω h) w - w) ∈ I.form.flip.ker
  rw [map_sub, opposite_source, LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.mpr (LinearMap.ext fun z ↦ right_diagonal Ω I b h z _)

/-- The projection from the conjugate of the full lift is fixed on
all representatives. Its domain uses the original normalized oscillator. -/
theorem right_projection :
    let N := differences Ω (conjugateAction σ)
    ∃ f : Bar (CompletedTensor (Bar V) (Model l) ⧸ N) →L[ℂ]
        (CompletedTensor V (Model l) ⧸ I.form.flip.ker),
      IsOpenMap f ∧ Function.Surjective f ∧
      (∀ w, f (toBar (N.mkQ w)) = I.form.flip.ker.mkQ (oppositeTensor w)) ∧
      ∀ g w, f (conjugateAction (full Ω (conjugateAction σ)) g w) = (target Ω).onRight I g (f w) := by
  let N := differences Ω (conjugateAction σ)
  let R := I.form.flip.ker
  let j : (CompletedTensor (Bar V) (Model l) ⧸ N) →L⋆[ℂ] (CompletedTensor V (Model l) ⧸ R) :=
    ⟨N.mapQ R oppositeTensor.toLinearEquiv.toLinearMap (opposite_relations Ω I b),
      N.isQuotientMap_mkQ.continuous_iff.mpr (R.continuous_mkQ.comp oppositeTensor.continuous)⟩
  have ho : IsOpenMap j := IsOpenMap.of_comp N.continuous_mkQ N.mkQ_surjective
    (R.isOpenMap_mkQ.comp oppositeTensor.isOpenMap)
  refine ⟨j.comp ofBar, ho, ?_, fun _ ↦ rfl, ?_⟩
  · intro y
    obtain ⟨u, rfl⟩ := R.mkQ_surjective y
    obtain ⟨w, rfl⟩ := oppositeTensor.surjective u
    exact ⟨toBar (N.mkQ w), rfl⟩
  intro g w
  obtain ⟨v, hv⟩ := N.mkQ_surjective (ofBar w)
  have he : toBar (N.mkQ v) = w := congrArg toBar hv
  rw [← he]
  exact congrArg R.mkQ (opposite_target Ω g v)

end BMSZ.Analysis.Symplectic
