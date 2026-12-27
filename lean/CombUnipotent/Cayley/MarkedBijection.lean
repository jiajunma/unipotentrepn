import CombUnipotent.Cayley.HomReading
import CombUnipotent.Analysis.IntegralLeviClasses

/-! # The nonempty case of (9.16) with actual Hom spaces and the intrinsic determinant formula -/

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
variable (hr : PolarOrbit.Graded.Realizes C s) (hc : Correction p η)

/-- Forgetting the signs yields exactly the ordered signatures of the Hom spaces. -/
def Matches (t : Normal C) (hs : RowType C s 0) (E : ILS) : Prop :=
  ∀ n, SYD.value E.unmark n = (St.row t hs n).gradingSignature

theorem matches_iff (hs : RowType C s 0) : Matches t hs E ↔ Fits C t.X E := by
  rw [PolarOrbit.Graded.fits_iff,Matches]
  exact forall_congr' fun n ↦ by rw [signed_row]; rfl

def markings (t : Normal C) (hs : RowType C s 0) : Set ILS.MarkedPoint :=
  {j | ∃ E : ILS, Matches t hs E ∧ MYD.Typed s E ∧ E.marked = j}

def Describes (t : Normal C) (hs : RowType C s 0) (p : Cover G C) (η : G →* ℂ)
    (χ : G → ℂ) (j : ILS.MarkedPoint) : Prop :=
  ∃ E : ILS, Nonempty (HomReading p t hs E η χ) ∧ Matches t hs E ∧ MYD.Typed s E ∧ E.marked = j

theorem label_iff (e : Datum p t.X) (j : ILS.MarkedPoint) :
    Datum.label hr t.minus t.nilpotent hc e = j ↔ Describes t hr.row p η e.action j := by
  constructor
  · rintro rfl
    obtain ⟨F,⟨r⟩,hf,ht,he⟩ := Datum.spec hr t.minus t.nilpotent hc e
    exact ⟨F,⟨fromMatrix hr.row r⟩,(matches_iff _).mpr hf,ht,he⟩
  · rintro ⟨F,⟨r⟩,hf,ht,rfl⟩
    exact Datum.independent hr t.minus t.nilpotent hc e (r.matrix hr.row)
      ((matches_iff _).mp hf) ht

theorem equation_9_16 (hne : Nonempty (Datum p t.X)) :
    Set.BijOn (Datum.label hr t.minus t.nilpotent hc) Set.univ (markings t hr.row) := by
  simp only [markings,matches_iff]
  exact Datum.bijective hr t.minus t.nilpotent hc hne

include hc in
theorem unique_description {x : Module.End ℂ V} (e : Datum p x) (ht : t.X = x) :
    ∃! j, Describes t hr.row p η e.action j := by
  subst x
  exact ⟨_,(label_iff hr hc e _).mp rfl,fun j hj ↦ ((label_iff hr hc e j).mpr hj).symm⟩

include hc in
theorem independent {x : Module.End ℂ V} {r : Normal C} (ht : t.X = x) (hu : r.X = x)
    (e : Datum p x) {j k : ILS.MarkedPoint}
    (h : Describes t hr.row p η e.action j) (g : Describes r hr.row p η e.action k) : j = k := by
  have hl (u : Normal C) (hx : u.X = x) (q : ILS.MarkedPoint)
      (hq : Describes u hr.row p η e.action q) :
      ∃ (ha : x ∈ C.p) (hb : IsNilpotent x), Datum.label hr ha hb hc e = q := by
    clear ht hu h g
    subst x
    exact ⟨_,_,(label_iff (t := u) hr hc e q).mpr hq⟩
  obtain ⟨_,_,ha⟩ := hl t ht j h
  obtain ⟨_,_,hb⟩ := hl r hu k g
  exact ha.symm.trans hb

end Levi

end BMSZ.Cayley
