import CombUnipotent.Analysis.CartanPatchOrigin

/-! # Haar formula from the tangent data at a transverse point -/

noncomputable section
namespace BMSZ.Analysis.Polar.Seed

open RootDensity Real ClassicalSpace Set MeasureTheory
open scoped ENNReal

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X]
  {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]


namespace Origin
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ B] (D : Origin H M X B)
  (hf : R.Fits C) (hn : M.Native)

include D hf hn in
omit [T2Space G] [BorelSpace X] [BorelSpace G] in
theorem data_exists : ∃ A : H.Patch M X, Nonempty (A.Data B) := by
  obtain ⟨A,hp,hs,hr⟩ := D.patch_exists hf hn
  have h : A.domain ⊆ D.Ω ×ˢ (univ : Set (Coord R.rank)) := fun _ hx ↦ ⟨hs hx.1,mem_univ _⟩
  have he : A.param = product H M D.p := by
    rw [← hp]
    rfl
  have hm : Measurable A.p := hp.symm ▸ D.measurable
  refine ⟨A,?_⟩
  have hg : ∀ f, f = product H M D.p →
      ∃ F : Factors R D.m A.domain f B, F.ρ = D.F.ρ ∧ F.A = D.F.A := by
    rintro _ rfl
    exact ⟨D.F.restrict h,rfl,rfl⟩
  obtain ⟨F,hρ,hA⟩ := hg A.param he
  refine ⟨D.m,F,hm,hA.symm ▸ D.angular,?_,?_⟩
  · rw [hA]
    exact hr
  rw [hρ,he]
  exact fun x hx ↦ (D.F.smooth x ⟨hs hx.1,mem_univ _⟩).differentiableWithinAt

variable [Measure.IsAddHaarMeasure (volume : Measure X)]

def haar (dg : Measure G) [dg.IsHaarMeasure] : Symplectic.Formula R (M.coord R hf) dg :=
  Patch.haar (Classical.choice (D.data_exists hf hn).choose_spec) hf hn dg

end Origin
end BMSZ.Analysis.Polar.Seed
