import CombUnipotent.Analysis.IntegralTenTwist
import CombUnipotent.Analysis.PositiveOscillatorLift
import CombUnipotent.Analysis.QuotientDualTarget

/-! # The Howe condition and the Hermitian realization on the actual lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open Symplectic Heisenberg Heisenberg.TensorIdentification CompletedTensor
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {l : ℕ} {Ω : Oscillator (G × H) l} {π : H →* (E →L[ℂ] E)}

abbrev JointHowe (Ω : Oscillator (G × H) l) (π : H →* (E →L[ℂ] E)) :=
  Duality ((Symplectic.target Ω).onTensor E) (fun h ↦ CompletedTensor.map (π h) (Symplectic.source Ω h))

theorem full_howe (h : JointHowe Ω π) : Howe (full Ω π) := by
  let M := differences Ω π
  refine h.howe (q := M.mkQL) M.isOpenMap_mkQ M.mkQ_surjective (fun _ _ ↦ rfl) ?_
  intro a x
  have hv : CompletedTensor.map (π a) (Symplectic.source Ω a) x - x ∈ M :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,x,rfl⟩)
  exact (Submodule.Quotient.eq M).mpr hv

variable [MeasurableSpace H] {dh : Measure H}
  {U : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  {J₀ : Pairing E U} {f : E →L⋆[ℂ] U}
  {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor U (Model l))} {b : ℝ}
  {Λ : MatrixIntegral dh (coefficients π J₀) (fun h ↦ Ω.coeff (1,h)) p q b}

theorem realized_quotient (h : OscillatorLift Ω π f Λ) (hf : DenseRange f) :
    ∃ j : (CompletedTensor E (Model l) ⧸ Λ.form.ker) →L⋆[ℂ]
      (CompletedTensor U (Model l) ⧸ Λ.form.flip.ker),
      DenseRange j ∧ UnitaryForm (fun g ↦ (Symplectic.target Ω).onQuotient Λ g)
        (realize (Pairing.reduce Λ.form) j) ∧
      ∀ z, j (Λ.form.ker.mkQ z) = Λ.form.flip.ker.mkQ (conjMap f conjugation z) := by
  obtain ⟨B,hB,he,_⟩ := h.form
  have hp : ∀ x, Nonnegative (realize Λ.form (conjMap f conjugation) x x) := by
    intro x
    rw [realize_apply,← he]
    let y := Λ.form.ker.mkQ x
    change Nonnegative (B y y)
    constructor
    · by_cases hy : y = 0
      · simp [hy]
      exact (hB.positive y hy).le
    · have hy := congrArg Complex.im (hB.hermitian y y)
      rw [Complex.conj_im] at hy
      linarith
  have hd := conjMap_dense f (conjugation (l := l)) hf conjugation_dense
  let j := quotientConj Λ.continuous_form hd hp
  have he' : realize (Pairing.reduce Λ.form) j = B := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := Λ.form.ker.mkQ_surjective x
    obtain ⟨y,rfl⟩ := Λ.form.ker.mkQ_surjective y
    exact (he x y).symm
  exact ⟨j,quotientConj_dense _ _ hp,he'.symm ▸ hB,fun _ ↦ rfl⟩

end InductionStep

end BMSZ.Analysis.SectionTen
