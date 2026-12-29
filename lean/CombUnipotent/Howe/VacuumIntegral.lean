import CombUnipotent.Howe.VacuumTest
import CombUnipotent.Analysis.NativeFirstLift

/-!
# A single coefficient test on the integral theta lift

In JAMS 6.12 the radical is formed on the completed projective tensor.
If the quotient has the positive realization of 6.15, strict positivity
of a single diagonal integral detects the nonzero lift. The source
vector can be prescribed anywhere in the inverse compact vacuum type.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open MeasureTheory Symplectic Heisenberg Heisenberg.TensorIdentification
open QuotientDual BMSZ.Analysis.SectionTen.Moment

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) p q c)
  (a : CasselmanWallach P.source π)
  (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))

theorem integral_joint [Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker)] :
    P.JointMap π ((Symplectic.target P.ω).onQuotient I) I.form.ker.mkQL := by
  have := A.native.inv dg
  have : dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self dg]
    infer_instance
  have := Pairing.closed_kernel (A := I.form) I.continuous_form
  let D := I.form.ker
  refine ⟨inferInstance,D.mkQ_surjective,D.isOpenMap_mkQ,?_,fun _ _ ↦ rfl,?_⟩
  · obtain ⟨z,hz⟩ := exists_ne (0 : CompletedTensor E (Model P.dim) ⧸ D)
    obtain ⟨w,rfl⟩ := D.mkQ_surjective z
    exact fun e ↦ hz (DFunLike.congr_fun e w)
  intro g z
  obtain ⟨f,_,_,he,_⟩ := project_input P.ω I
  have ht : (differences P.ω π).mkQ
      (CompletedTensor.map (π g) (Symplectic.source P.ω g) z) =
      (differences P.ω π).mkQ z :=
    (Submodule.Quotient.eq _).mpr
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,z,rfl⟩))
  exact (he _).symm.trans ((congrArg f ht).trans (he z))

variable {x : E} (hx : x ≠ 0) (hk : ∀ k : A.native.K, π k.val⁻¹ x = P.sourceCharacter k • x)

include a s hx hk

theorem integral_vacuum :
    Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker) ↔
      I.form.ker.mkQ (pureTensor x (Vacuum.vector P.dim)) ≠ 0 :=
  ⟨fun _ ↦ (integral_joint I).vacuum_nonzero a s hx hk, fun h ↦ nontrivial_of_ne _ _ h⟩

/-- No positivity is needed to test nonvanishing against the opposite tensor. -/
theorem integral_coefficient :
    Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker) ↔
      ∃ y w, (∫ g, J (π g x) y * P.ω.coeff (1,g) (Vacuum.vector P.dim) w ∂dg) ≠ 0 := by
  let t := pureTensor x (Vacuum.vector P.dim)
  have hv : I.form.ker.mkQ t = 0 ↔ I.form t = 0 := Submodule.Quotient.mk_eq_zero I.form.ker
  rw [integral_vacuum I a s hx hk,Ne,hv]
  have ht (y w) : I.form t (pureTensor y w) =
      ∫ g, J (π g x) y * P.ω.coeff (1,g) (Vacuum.vector P.dim) w ∂dg :=
    I.formula _ _ _ _
  constructor
  · intro h
    by_contra! hz
    let L : CompletedTensor V (Model P.dim) →L[ℂ] ℂ :=
      ⟨I.form t,I.continuous_form.comp (continuous_const.prodMk continuous_id)⟩
    have he : L = 0 := CompletedTensor.ext _ _ (fun y w ↦ (ht y w).trans (hz y w))
    exact h (congrArg ContinuousLinearMap.toLinearMap he)
  rintro ⟨y,w,h⟩ e
  exact h ((ht y w).symm.trans (LinearMap.congr_fun e _))

theorem positive_integral_iff {f : E →L⋆[ℂ] V} (b : Positive.OscillatorLift P.ω π f I) :
    Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker) ↔
      0 < (∫ g, J (π g x) (f x) *
        P.ω.coeff (1,g) (Vacuum.vector P.dim) (bar (Vacuum.vector P.dim)) ∂dg).re := by
  obtain ⟨B,hB,_,he⟩ := b.form
  rw [integral_vacuum I a s hx hk,← he]
  exact ⟨hB.positive _,fun h e ↦ by simp [e] at h⟩

/-- For a positive realization the one coefficient detects precisely
the simple integral quotients. -/
theorem positive_integral {f : E →L⋆[ℂ] V} (b : Positive.OscillatorLift P.ω π f I)
    (hn : Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker)) :
    Positive.Irreducible (fun g ↦ ((Symplectic.target P.ω).onQuotient I g).toLinearMap) := by
  obtain ⟨B,hB,_⟩ := b.form
  have hm : P.HasVacuumType π := ⟨x,hx,hk⟩
  exact hm.positive a s (integral_joint I) hB

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
