import CombUnipotent.Theory.MixedParameterLinearPad

/-! # Attainment of every power rank on the same nilpotent element -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {T : Module.End ℂ V} {xs ys : DualPart}

theorem prepend {a : ℕ} (hs : (a :: xs).SortedGE) (t : HasColumns T xs)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (hw : finrank ℂ W = (a :: xs).sum) :
    ∃ X : Module.End ℂ W, HasColumns X (a :: xs) := by
  let d := finrank ℂ (ker T)
  have hd : d ≤ a := by
    have h := kernel_dimension t 1
    rw [pow_one] at h
    have ha := (sorted_cons.mp hs).1
    have ht : (xs.take 1).sum = Orbit.first xs := by cases xs <;> simp [Orbit.first]
    exact (h.trans ht).le.trans ha
  let U := ker T × (Fin (a-d) → ℂ)
  have hu : finrank ℂ U = a := by
    rw [finrank_prod,Module.finrank_pi,Fintype.card_fin]
    exact Nat.add_sub_of_le hd
  obtain ⟨j,inj⟩ := padded T (a-d)
  have ht := shift_columns j inj t
  rw [show finrank ℂ (ker T × (Fin (a-d) → ℂ)) = a from hu] at ht
  exact move_columns ht hw

theorem realize {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hs : xs.SortedGE) (h : finrank ℂ V = xs.sum) :
    ∃ T : Module.End ℂ V, HasColumns T xs := by
  induction xs generalizing V with
  | nil =>
    refine ⟨0,fun i ↦ ?_⟩
    have he := Submodule.finrank_le (range ((0 : Module.End ℂ V)^i))
    rw [h,List.sum_nil] at he
    simpa only [powerRank,List.drop_nil,List.sum_nil] using Nat.eq_zero_of_le_zero he
  | cons a xs ih =>
    obtain ⟨T,t⟩ := ih (V := Fin xs.sum → ℂ) (sorted_cons.mp hs).2
      (by rw [Module.finrank_pi,Fintype.card_fin])
    exact prepend hs t h

end Segment

end BMSZ.Theory.MixedParameter
