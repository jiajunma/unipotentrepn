import CombUnipotent.Theory.MixedBoundOrbitFinite

/-! # A finite invariant for complex nilpotent conjugacy -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
   {C : ClassicalSpace V} {x y : End ℂ V}


theorem vanishing_column (x : End ℂ V) (i : ℕ) (hi : finrank ℂ V ≤ i) :
    column x i = 0 := by
  by_contra! he
  have h (j : ℕ) (hj : j ≤ i+1) : powerRank x j + j ≤ finrank ℂ V := by
    induction j with
    | zero => rw [Orbit.rank_zero,add_zero]
    | succ j ih =>
      have hc := column_antitone x (show j ≤ i by omega)
      specialize ih (by omega)
      rw [rank_step x j] at ih
      omega
  have := h (i+1) le_rfl
  omega

theorem nilpotent_degree (hx : IsNilpotent x) : x ^ finrank ℂ V = 0 := by
  obtain ⟨n,hn⟩ := hx
  have h (j : ℕ) : powerRank x (finrank ℂ V+j) = powerRank x (finrank ℂ V) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc]
      conv_rhs => rw [← ih,rank_step,vanishing_column x _ (by omega),zero_add]
  have he := (h n).symm
  rw [powerRank,powerRank,pow_add,hn,mul_zero,LinearMap.range_zero,finrank_bot] at he
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)

abbrev Profile (V : Type) [AddCommGroup V] [Module ℂ V] :=
  Fin (finrank ℂ V) → Fin (finrank ℂ V + 1)

def profile (x : End ℂ V) : Profile V :=
  fun i ↦ ⟨powerRank x i,Nat.lt_succ_of_le (Submodule.finrank_le _)⟩

theorem profile_equal (hx : IsNilpotent x) (hy : IsNilpotent y)
    (h : profile x = profile y) (i : ℕ) : powerRank x i = powerRank y i := by
  by_cases hi : i < finrank ℂ V
  · exact congrArg Fin.val (congrFun h ⟨i,hi⟩)
  have ht := Nat.le_of_not_gt hi
  rw [powerRank,powerRank,pow_eq_zero_of_le ht (nilpotent_degree hx),
    pow_eq_zero_of_le ht (nilpotent_degree hy)]

theorem common_orbit (hx : IsNilpotent x) (hy : IsNilpotent y)
    (h : profile x = profile y) (hx' : x ∈ C.g) (hy' : y ∈ C.g) : FullOrbit C x y := by
  have hc := nilpotent_columns (nilpotent_degree hx)
  exact (nilpotent_isometry rfl hx' hy' hc).mpr
    (fun i ↦ (profile_equal hx hy h i).symm.trans (hc i))

end BMSZ.Theory.MixedBound
