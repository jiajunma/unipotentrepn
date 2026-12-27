import CombUnipotent.Cayley.ConjugateDatum

/-! # Equality of admissible marked orbits is equivalent to actual conjugacy on the cover -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}
variable {x y : Module.End ℂ V} {g i : G} (hg : (p.rep g).conj x = y)
open BMSZ.Analysis.SectionTen.Moment PolarOrbit.Graded
variable (hr : Realizes C s) (hc : Correction p η)
  (hx : x ∈ C.p) (hn : IsNilpotent x) (hy : y ∈ C.p) (hm : IsNilpotent y)

theorem label_transport (e : Datum p x) :
    Datum.label hr hy hm hc (transportDatum hg e) = Datum.label hr hx hn hc e :=
  same_label hg hr hc hx hn hy hm _ _ (transport_action hg e)

omit [FiniteDimensional ℂ V] in
theorem inverse_conj (h : (p.rep g).conj x = y) : (p.rep g⁻¹).conj y = x := by
  rw [map_inv,← h]
  exact (p.rep g).conj.symm_apply_apply x

/-- Identity of the markings is a complete invariant, including the base orbit. -/
theorem labels_iff (e : Datum p x) (d : Datum p y) :
    Datum.label hr hx hn hc e = Datum.label hr hy hm hc d ↔
      ∃ (g : G) (h : (p.rep g).conj x = y), transportDatum h e = d := by
  constructor
  · intro h
    obtain ⟨E,_,hf,_,he⟩ := Datum.spec hr hx hn hc e
    obtain ⟨F,_,hf',_,he'⟩ := Datum.spec hr hy hm hc d
    have ha := ILS.marked_eq.mp (he.trans (h.trans he'.symm))
    have hs : SameRows C C x y := by
      intro n a ha'
      rw [← hf n a ha',← hf' n a ha',(cell_eq n).mp (ha n) a ha']
    obtain ⟨a,ha,ha'⟩ := (same_iff hx hy hn hm).mp hs
    obtain ⟨i,rfl⟩ := p.onto a ha
    exact ⟨i,ha',Datum.injective hr hy hm hc ((label_transport ha' hr hc hx hn hy hm e).trans h)⟩
  rintro ⟨i,hi,rfl⟩
  exact (label_transport hi hr hc hx hn hy hm e).symm

include hr hc hx hn hy hm in
theorem unambiguous (e : Datum p x) (h : (p.rep g).conj x = y) (k : (p.rep i).conj x = y) :
    transportDatum h e = transportDatum k e :=
  Datum.injective hr hy hm hc ((label_transport h hr hc hx hn hy hm e).trans
    (label_transport k hr hc hx hn hy hm e).symm)

include hr hc hx hn hy hm hg in
theorem transport_bijective : Function.Bijective (transportDatum hg) := by
  refine ⟨fun d e h ↦ Datum.injective hr hx hn hc ?_,fun e ↦ ?_⟩
  · rw [← label_transport hg hr hc hx hn hy hm d,h,label_transport]
  refine ⟨transportDatum (inverse_conj hg) e,Datum.injective hr hy hm hc ?_⟩
  rw [label_transport hg hr hc hx hn hy hm,label_transport (inverse_conj hg) hr hc hy hm hx hn]


omit [FiniteDimensional ℂ V] in
theorem nonempty_iff (h : (p.rep g).conj x = y) :
    Nonempty (Datum p x) ↔ Nonempty (Datum p y) :=
  ⟨Nonempty.map (transportDatum h),Nonempty.map (transportDatum (inverse_conj h))⟩

end Levi

end BMSZ.Cayley
