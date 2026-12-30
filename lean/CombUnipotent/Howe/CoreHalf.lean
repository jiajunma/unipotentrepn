import CombUnipotent.AC.CartanEstimate

/-! # The half-dimension inequality including every top piece -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
variable [FiniteDimensional ℂ V]

theorem piece_upper {ys : DualPart} (hy : (shape Q ys).Nonempty)
    {x : Module.End ℂ V} (hp : x ∈ Q.p) (hx : x ∈ shapeClosure Q ys) :
    2 * dim (tracePoint Q '' Mode.graded.orbit Q x) ≤ dim (tracePoint Q '' shape Q ys) := by
  by_cases h : x ∈ shape Q ys
  · obtain ⟨hk,_,hg,_⟩ := dimensions Q x hp.1
    rw [shape_orbit h,hk,hg,(half_rank Q x hp).2.2.2]
  exact (single_piece (half_rank Q) (dimensions Q) (drop (dimensions Q)) hy hp hx h).le

theorem support_upper {ys : DualPart} (hy : (shape Q ys).Nonempty)
    {S : Set (Module.End ℂ V)} (hp : S ⊆ Q.p) (hc : S ⊆ shapeClosure Q ys) :
    2 * dim (tracePoint Q '' S) ≤ dim (tracePoint Q '' shape Q ys) := by
  let d := dim (tracePoint Q '' shape Q ys)
  have hn (x) (hx : x ∈ S) : x ^ ys.length = 0 := by
    have hz := (closure_rank Q ys (hc hx)).2 ys.length
    simp only [powerRank,List.drop_length,List.sum_nil,Nat.le_zero] at hz
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  obtain ⟨T,ht,hts,he⟩ := finite_pieces Q _ S hp hn
  let R (y : T) := tracePoint Q '' Mode.graded.orbit Q y.val
  have hle : tracePoint Q '' S ⊆ ⋃ y, R y := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,h⟩ := he z hz
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,_,h,rfl⟩
  have := ht.fintype
  have h₀ : dim (tracePoint Q '' S) ≤ d/2 := by
    refine le_trans (dim_mono hle) (ClassicalOrbit.range_union R (Set.finite_range _) ?_)
    intro y
    have h : 2 * dim (R y) ≤ d := piece_upper hy (hp (hts y.prop)) (hc (hts y.prop))
    omega
  change 2 * dim (tracePoint Q '' S) ≤ d
  omega

end BMSZ.AC.Boundary
