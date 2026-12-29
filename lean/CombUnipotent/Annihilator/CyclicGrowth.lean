import CombUnipotent.Annihilator.CyclicEquations

/-! # The cyclic bound from the dimension of the graded support -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.PBW
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Module MvPolynomial Wall
open scoped Classical Pointwise


open Cyclic
variable {R E : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
    (P : PBW E R) [FiniteDimensional ℂ E] (M : Fibre R) (v : M.V)

theorem restricted {r : ℕ} (b : Basis (Fin r) ℂ (Module.End ℂ P.filt.V)) :
    NormalImages.Restricted (symbolIdeal P.filt M v b) (DualSpace.dim (P.cyclic M v)) := by
  intro s
  let d := DualSpace.dim (P.cyclic M v)
  choose a ha using fun i : Fin (d+1) ↦ P.represents ((coordinates P.filt).choose (b.coord (s i)))
  have hn : ¬ DualSpace.Dense (P.cyclic M v) a :=
    fun h ↦ Nat.not_succ_le_self d ((DualSpace.dim_spec _).1 _ _ h)
  unfold DualSpace.Dense at hn
  push Not at hn
  obtain ⟨p,hp,he⟩ := hn
  refine ⟨p,he,fun z hz ↦ ?_⟩
  obtain ⟨y,ey,hy,hy'⟩ := Cyclic.extension P.filt M v b z hz
  obtain ⟨l,rfl⟩ := P.descends y hy
  have hh : z ∘ s = (l.comp P.gen) ∘ a := by
    rw [← ey]
    exact funext fun i ↦ ha i ⊥ l hy
  rw [hh]
  exact hp _ ⟨l,rfl,hy'⟩

/-- Issue 142, including nonfaithful modules and the zero vector. -/
theorem cyclic_growth : P.CyclicGrowth := by
  intro M v
  have : FiniteDimensional ℂ P.filt.V := Module.Finite.of_fg P.filt.fg
  let b := Module.finBasis ℂ (Module.End ℂ P.filt.V)
  obtain ⟨C,hC⟩ := NormalImages.uniform (V := M.V) _ (P.restricted M v b)
  exact ⟨C,fun n ↦ hC _ (finiteMap_zero P.filt M v b n) n _ (spans P.filt M v b n)⟩

end BMSZ.Counting.Continuation.AV.PBW
