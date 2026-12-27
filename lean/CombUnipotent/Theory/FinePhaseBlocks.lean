import CombUnipotent.Theory.FinePhaseMatrix

/-! # The normal generation test on the product of compact GL factors -/

noncomputable section

namespace BMSZ.Theory.FinePhase
open Matrix Submodule
open scoped Classical InnerProductSpace RealInnerProductSpace

open BMSZ.Orbit
open GLPrincipal (Factors)
open GLUnitary (Piece)
variable {b : DualPart}

/-- Place an isometry in just one compact GL block. -/
def single (i : Fin b.length) : Rot (Piece b i) →* Factors b :=
  (MonoidHom.mulSingle (fun j ↦ GL (Piece b j) ℝ) i).comp unit

theorem single_orth (i : Fin b.length) (f : Rot (Piece b i)) (j : Fin b.length) :
    (single i f j).valᵀ = (single i f j).inv := by
  change (Pi.mulSingle (M := fun j ↦ GL (Piece b j) ℝ) i (unit f) j).valᵀ = _
  by_cases he : j = i
  · subst j
    have h : single i f i = unit f := Pi.mulSingle_eq_same _ _
    rw [Pi.mulSingle_eq_same,h,transpose]
  · have h : single i f j = 1 := Pi.mulSingle_eq_of_ne he _
    rw [Pi.mulSingle_eq_of_ne he,h]
    exact Matrix.transpose_one

private theorem assemble {I : Type} [DecidableEq I] [Fintype I] {M : I → Type}
    [∀ i, Group (M i)] (N : Subgroup (∀ i, M i)) (g : ∀ i, M i)
    (h : ∀ i, Pi.mulSingle i (g i) ∈ N) : g ∈ N := by
  have hs (s : Finset I) : (fun i ↦ if i ∈ s then g i else 1) ∈ N := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show (fun i ↦ if i ∈ (∅ : Finset I) then g i else 1) = (1 : ∀ i, M i) by
        funext i; simp]
      exact N.one_mem
    | @insert i s hi ih =>
      convert N.mul_mem (h i) ih using 1
      funext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj]
  simpa using hs Finset.univ

/-- Generation in the product, with no connectedness assumption. -/
theorem product (N : Subgroup (Factors b))
    (h : ∀ i, ∀ f : Rot (Piece b i), single i f ∈ N)
    (g : Factors b) (hg : ∀ j, (g j).valᵀ = (g j).inv) : g ∈ N := by
  apply assemble N g
  intro i
  obtain ⟨f,hf⟩ := onto (g i) (hg i)
  rw [← hf]
  exact h i f

end BMSZ.Theory.FinePhase
