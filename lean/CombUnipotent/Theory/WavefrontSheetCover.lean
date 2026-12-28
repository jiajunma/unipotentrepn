import CombUnipotent.Theory.WavefrontSheetBranches

/-! # Local lifts exhaust the incidence map over a sufficiently small window -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

variable {hp : Isotropic C P} {ν : Measure (Vertical C P)}
    {M : Orbital hp.adapted.space ys} {D : Orbital C (induceComplex s (finrank ℂ P) ys)}
variable {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
    {ht : RealElement C T} {hc : HasColumns T (induceComplex s (finrank ℂ P) ys)}
variable (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)

include hs hk hd hb

theorem Branches.cover (B : Branches hp ν M D hN hn ht hc)
    {x : Chart V} (hx : x ∈ B.region) {Q : Submodule ℂ V} (hq : Q ∈ flags hp N (chart.symm x)) :
    ∃! i : flags hp N T, Q ∈ B.A i := by
  have hz := class_of_flag hp hs hk hb hN hn hx.1 ⟨Q,hq⟩
  have hf := finite_on hp hs hk hd hb hN hn ht hc hz
  choose a ha using fun i ↦
    ((B.data i).inverse _ (Set.mem_iInter.mp hx.2 i) hz).exists
  let b : flags hp N T → flags hp N (chart.symm x) := fun i ↦ ⟨a i,(ha i).1⟩
  have hi : Function.Injective b := by
    intro i j hij
    have he : a i = a j := congrArg Subtype.val hij
    by_contra h
    exact Set.disjoint_left.mp (B.disjoint h) (ha i).2 (he.symm ▸ (ha j).2)
  have hsur := ((Nat.bijective_iff_injective_and_card b).mpr
    ⟨hi,(card_eq_on hp hs hk hd hb hN hn ht hc hz).symm⟩).2
  obtain ⟨i,he⟩ := hsur ⟨Q,hq⟩
  have he' : a i = Q := congrArg Subtype.val he
  have hQi : Q ∈ B.A i := he' ▸ (ha i).2
  refine ⟨i,hQi,?_⟩
  intro j hj
  by_contra h
  exact Set.disjoint_left.mp (B.disjoint h) hj hQi

end BMSZ.Theory.WavefrontRow.Incidence
