import CombUnipotent.Theory.WavefrontFibreLevel

/-! # Aligning the inducing flags by a centralizing reflection -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

variable {g : V ≃ₗ[ℂ] V} {i : ℕ}

/-- A conjugacy with the same inducing subspace at both ends. -/
def Over (C : ClassicalSpace V) (P : Submodule ℂ V) (X Y : Module.End ℂ V) :=
  ∃ g, Conjugate C C X Y g ∧ g ∈ fixSpace P

omit [FiniteDimensional ℂ V] in
theorem at_level (hg : Conjugate C C X Y g) {x : V} (hx : x ∈ level X i) :
    g x ∈ level Y i := by
  refine ⟨mem_ker.mpr (by rw [hg.act,mem_ker.mp hx.1,map_zero]),?_⟩
  obtain ⟨v,hv⟩ := hx.2
  exact ⟨g v,by rw [hg.power,hv]⟩

theorem single (hg : Conjugate C C X Y g) (hx : AtLevel C P X i) (hy : AtLevel C P Y i)
    (hd : column Y i = finrank ℂ P) : Over C P X Y := by
  refine ⟨g,hg,mem_fixSpace.mpr ?_⟩
  exact fun x h ↦ (Submodule.eq_of_le_of_finrank_eq hy.sub hd.symm).ge
    (at_level hg (hx.sub h))

theorem reflection (hg : Conjugate C C X Y g)
    (hx : AtLevel C P X i) (hy : DoubleLevel C Y P i)
    {z : V} (hz : (Y^i) z ∈ level Y i) (hn : C.B ((Y^i) z) z ≠ 0)
    {a : V ≃ₗ[ℂ] V} (ha : a ∈ realCentralizer C Y)
    (hr : ∀ v, (Y^i) v ∈ level Y i → a ((Y^i) v) =
      (Y^i) v - (2 * C.B ((Y^i) v) z / C.B ((Y^i) z) z) • (Y^i) z) :
    Over C P X Y := by
  have h (x) (h : x ∈ P) : g x ∈ P ∨ (g.trans a) x ∈ P := by
    obtain ⟨v,rfl⟩ := (hx.sub h).2
    have h' := at_level hg (hx.sub h)
    rw [← hg.power] at h'
    rw [LinearEquiv.trans_apply,← hg.power]
    have hi : C.B ((Y^i) (g v)) (g v) = 0 := by rw [hg.power,hg.form,hx.iso _ _ h h]
    rw [hr _ h']
    exact hy.alternatives hz hn _ h' hi
  rcases fixSpace_or h with he|he
  · exact ⟨g,hg,he⟩
  have hc : Conjugate C C Y Y a := ⟨⟨rfl,rfl,ha.1.1,ha.1.2⟩,ha.2⟩
  exact ⟨_,hg.trans hc,he⟩

end BMSZ.Theory.WavefrontRow.Incidence
