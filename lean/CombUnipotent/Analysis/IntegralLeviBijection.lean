import CombUnipotent.Analysis.IntegralLeviToggle
import CombUnipotent.Analysis.IntegralLeviResult

/-! # Admissible isotropy lines and all markings in (9.16) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical
universe u
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {η : G →* ℂ} {E F : ILS} {b : Kind} {χ : G → ℂ}
  {A B : isotropy C x →* ℂ} {g : V ≃ₗ[ℂ] V}


namespace Datum

variable (hr : Realizes C b) (hx : x ∈ C.p) (hn : IsNilpotent x)
  (hc : Correction s η)

def label (e : Datum s x) : MarkedPoint := (e.read hr hx hn hc).choose.marked

theorem spec (e : Datum s x) :
    ∃ E : ILS, Nonempty (Reading s x E η e.action) ∧ Fits C x E ∧ MYD.Typed b E ∧
      E.marked = label hr hx hn hc e := by
  obtain ⟨a,d,t⟩ := (e.read hr hx hn hc).choose_spec
  exact ⟨_,a,d,t,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem test (e : Datum s x) (r : Reading s x E η e.action) (T : RowTests s x) (i : T.rows) :
    e.action (T.lift i) = η (T.lift i) * bit (pattern T E i) := by
  rw [r.probe (T.probe i) ((T.active _).mp i.prop).1,pattern_bit]

theorem independent (e : Datum s x) (r : Reading s x F η e.action)
    (hf : Fits C x F) (ht : MYD.Typed b F) : label hr hx hn hc e = F.marked := by
  obtain ⟨E,⟨r'⟩,he,ht',hl⟩ := spec hr hx hn hc e
  obtain ⟨T⟩ := row_tests s hx hn
  have h : pattern T E = pattern T F := by
    funext i
    exact bit_inj (mul_left_cancel₀ (char_nonzero η _) ((e.test r' T i).symm.trans (e.test r T i)))
  rw [← hl,← diagram_pattern T hr he he ht',h,diagram_pattern T hr he hf ht]

theorem injective : Function.Injective (label hr hx hn hc) := by
  intro e f h
  obtain ⟨E,⟨r⟩,_,_,hE⟩ := spec hr hx hn hc e
  obtain ⟨F,⟨r'⟩,_,_,hF⟩ := spec hr hx hn hc f
  have hh := marked_eq.mp (hE.trans (h.trans hF.symm))
  apply e.unique f hr hx hn
  intro n a hd j hp
  rw [r.probe hp hd,r'.probe hp hd,(cell_eq n).mp (hh n) a hp.sign]

theorem bijective (hne : Nonempty (Datum s x)) :
    Set.BijOn (label hr hx hn hc) Set.univ
      {j | ∃ F : ILS, Fits C x F ∧ MYD.Typed b F ∧ F.marked = j} := by
  refine ⟨?_,(injective hr hx hn hc).injOn,?_⟩
  · intro e _
    obtain ⟨_,_,he,ht,h⟩ := spec hr hx hn hc e
    exact ⟨_,he,ht,h⟩
  rintro _ ⟨F,hf,ht,rfl⟩
  obtain ⟨e⟩ := hne
  obtain ⟨T⟩ := row_tests s hx hn
  obtain ⟨E,⟨r⟩,he,_,_⟩ := spec hr hx hn hc e
  let I := Finset.univ.filter fun i ↦ pattern T E i ≠ pattern T F i
  obtain ⟨d,hd⟩ := toggle T hr hx hn e I
  obtain ⟨U,⟨u⟩,hu,tu,hU⟩ := spec hr hx hn hc d
  have h : pattern T U = pattern T F := by
    funext i
    have hz := hd i
    rw [d.test u T i,e.test r T i,mul_assoc] at hz
    apply bit_inj
    rw [mul_left_cancel₀ (char_nonzero η _) hz]
    simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]
    cases pattern T E i <;> cases pattern T F i <;> simp [bit]
  refine ⟨d,Set.mem_univ _,?_⟩
  rw [← hU,← diagram_pattern T hr he hu tu,h,diagram_pattern T hr he hf ht]

end Datum

end BMSZ.Analysis.SectionTen.Moment.Cycle
