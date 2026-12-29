import CombUnipotent.AC.FinitePieces
import CombUnipotent.AC.TangentRank
import CombUnipotent.AC.Boundary
import CombUnipotent.AC.DualUnions

/-! # Reducing the Cartan boundary inequality to dimensions on full orbits -/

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

theorem small_full {x : Module.End ℂ V} {ys : DualPart}
    (hx : x ∈ shapeClosure Q ys) (hn : x ∉ shape Q ys) :
    Mode.full.orbit Q x ⊆ shapeClosure Q ys ∧ Disjoint (Mode.full.orbit Q x) (shape Q ys) := by
  let := Zariski.topology (Module.End ℂ V)
  refine ⟨?_,Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨g,hg,rfl⟩
    have hc : Continuous g.conj := Zariski.continuous_linear g.conj.toLinearMap
    have hs : shape Q ys ⊆ g.conj ⁻¹' shapeClosure Q ys :=
      fun _ h ↦ _root_.subset_closure (shape_conjugate h hg)
    exact closure_minimal hs (isClosed_closure.preimage hc) hx
  rintro _ ⟨g,hg,rfl⟩ he
  apply hn
  have ht := shape_conjugate he (Q.isometryGroup.inv_mem hg)
  change g.symm.conj (g.conj x) ∈ shape Q ys at ht
  rwa [LinearEquiv.conj_symm_conj] at ht

theorem single_piece (hr : HalfRank Q) (hd : OrbitDimension Q)
    (hb : DimensionDrop Q) {ys : DualPart} (hy : (shape Q ys).Nonempty)
    {x : Module.End ℂ V} (hp : x ∈ Q.p) (hx : x ∈ shapeClosure Q ys)
    (hn : x ∉ shape Q ys) :
    2 * dim (tracePoint Q '' Mode.graded.orbit Q x) < dim (tracePoint Q '' shape Q ys) := by
  have h := small_full hx hn
  have hne : (Mode.full.orbit Q x).Nonempty := ⟨x,1,Q.isometryGroup.one_mem,rfl⟩
  have he := hb ys hy _ hne h.1 h.2
  obtain ⟨hk,_,hg,_⟩ := hd x hp.1
  rw [hg,(hr x hp).2.2.2] at he
  rwa [hk]

theorem strict_of_finite (hr : HalfRank Q) (hf : FinitePieces Q) (hd : OrbitDimension Q)
    (hb : DimensionDrop Q) : StrictBoundary Q := by
  intro ys hy S hne hp hc hs
  let d := dim (tracePoint Q '' shape Q ys)
  have hn (x) (hx : x ∈ S) : x ^ ys.length = 0 := by
    have hz := (closure_rank Q ys (hc hx)).2 ys.length
    simp only [powerRank,List.drop_length,List.sum_nil,Nat.le_zero] at hz
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  obtain ⟨T,ht,hts,he⟩ := hf _ S hp hn
  have hu (x) (hx : x ∈ S) : 2 * dim (tracePoint Q '' Mode.graded.orbit Q x) < d :=
    single_piece hr hd hb hy (hp hx) (hc hx) (Set.disjoint_left.mp hs hx)
  obtain ⟨x,hx⟩ := hne
  have hpos := hu x hx
  let R (y : T) := tracePoint Q '' Mode.graded.orbit Q y.val
  have hle : tracePoint Q '' S ⊆ ⋃ y, R y := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,h⟩ := he z hz
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,_,h,rfl⟩
  have := ht.fintype
  have h₀ : dim (tracePoint Q '' S) ≤ (d-1)/2 := by
    refine le_trans (dim_mono hle) (ClassicalOrbit.range_union R (Set.finite_range _) ?_)
    intro y
    have h : 2 * dim (R y) < d := hu _ (hts y.prop)
    omega
  change 2 * dim (tracePoint Q '' S) < d
  omega

end BMSZ.AC.Boundary
