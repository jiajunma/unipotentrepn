import CombUnipotent.Theory.WavefrontFibreTop

/-! # The projected cycle evaluates to the number of geometric flags -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

variable (hp : Isotropic C P) (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)
    (hN : RealElement hp.adapted.space N) (hl : Below N ys)
    (ht : RealElement C T) (hc : HasColumns T (induceComplex s (finrank ℂ P) ys))

include hs hk hd hb hN hl ht hc

theorem finite : Finite (flags hp N T) ∧ Nat.card (flags hp N T) ≤ 2 := by
  by_cases h : (flags hp N T).Nonempty
  · obtain ⟨_,_,_,_,_,_,_,he,hf⟩ := intersection hp hs hk hd hb hN hl ht hc h
    constructor
    · apply (Nat.card_pos_iff.mp _).2
      rw [he,hf]
      exact SYD.multiplicity_pos _ _ _
    rw [he,hf,SYD.multiplicity]
    split_ifs <;> omega
  rw [Set.not_nonempty_iff_eq_empty.mp h]
  exact ⟨Set.finite_empty,by simp⟩

theorem projected_card {a : OrbitCycle C (induceComplex s (finrank ℂ P) ys)}
    (ha : Projected hp N a) :
    a (RealClasses.ofMatrix ht hc) = (Nat.card (flags hp N T) : ℤ) := by
  by_cases h : (flags hp N T).Nonempty
  · obtain ⟨_,X,hx,hx',hy,ho,hz,he,_⟩ := intersection hp hs hk hd hb hN hl ht hc h
    rw [← hz,ha.weight _ hx hx' hy ho,he]
  suffices hz : RealClasses.ofMatrix ht hc ∉ a.support by
    rw [Finsupp.notMem_support_iff.mp hz,Set.not_nonempty_iff_eq_empty.mp h]
    simp
  intro hz
  obtain ⟨X,hx,hx',hy,_,he⟩ := (ha.support _).mp hz
  obtain ⟨g,hg,hf⟩ := (RealClasses.ofMatrix_eq hx hx' ht hc).mp he
  exact h ⟨_,X,hy,g,⟨⟨rfl,rfl,hg.1,hg.2⟩,hf⟩,rfl⟩

end BMSZ.Theory.WavefrontRow.Incidence
