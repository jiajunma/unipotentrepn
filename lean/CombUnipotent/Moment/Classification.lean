import CombUnipotent.Moment.Realization
import CombUnipotent.Orbit.RealClasses

/-! # The bijection of (9.12) with trailing zero multiplicities identified -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open Analysis Mode

variable {s : Kind}

def points (s : Kind) (z : Signs) : Set Point :=
  {w | ∃ E, Typed s E ∧ sig E = z ∧ point E = w}

def orbits : Set (Set (Module.End ℂ V)) :=
  {O | ∃ T ∈ C.p, IsNilpotent T ∧ graded.orbit C T = O}

def locus (w : Point) : Set (Module.End ℂ V) :=
  {T | T ∈ C.p ∧ IsNilpotent T ∧ pair C T = w.val}

theorem locus_point (E : SYD) (T : Module.End ℂ V) :
    T ∈ locus C (point E) ↔ T ∈ C.p ∧ Reads C T E :=
  ⟨fun h ↦ ⟨h.1,h.2.1,congrFun h.2.2⟩,fun h ↦ ⟨h.1,h.2.nilpotent,funext h.2.rows⟩⟩

theorem locus_eq [FiniteDimensional ℂ V] {T : Module.End ℂ V} {E : SYD} (ht : T ∈ C.p) (h : Reads C T E) :
    locus C (point E) = graded.orbit C T := by
  rw [orbit_eq C ht h]
  exact Set.ext (locus_point C E)

theorem locus_injective {x y : Point} (hx : (locus C x).Nonempty)
    (he : locus C x = locus C y) : x = y := by
  obtain ⟨T,ht⟩ := hx
  have hy : T ∈ locus C y := he ▸ ht
  exact Subtype.ext (ht.2.2.symm.trans hy.2.2)

theorem orbits_nonempty {O : Set (Module.End ℂ V)} (h : O ∈ orbits C) : O.Nonempty := by
  obtain ⟨T,_,_,rfl⟩ := h
  exact ⟨T,1,(graded.group C).one_mem,rfl⟩

variable {C} [FiniteDimensional ℂ V]

theorem bijective (hs : RowType C s 0) :
    Set.BijOn (locus C) (points s C.gradingSignature) (orbits C) := by
  have hm : Set.MapsTo (locus C) (points s C.gradingSignature) (orbits C) := by
    rintro _ ⟨E,h,hz,rfl⟩
    obtain ⟨T,ht,r⟩ := Strings.realize hs h hz
    exact ⟨T,ht,r.nilpotent,(locus_eq C ht r).symm⟩
  refine ⟨hm,fun _ hx _ _ ↦ locus_injective C (orbits_nonempty C (hm hx)),?_⟩
  rintro _ ⟨T,ht,⟨n,hn⟩,rfl⟩
  have r := extract_reads C hn
  exact ⟨_,⟨_,r.typed ht hs,r.signature ht,rfl⟩,locus_eq C ht r⟩

/-- The map in (9.12), with the inverse given by the entire matrix locus. -/
def classification (hs : RowType C s 0) : orbits C ≃ points s C.gradingSignature :=
  (Equiv.ofBijective _ (bijective hs).bijective).symm

theorem classification_symm (hs : RowType C s 0) (w : points s C.gradingSignature) :
    ((classification hs).symm w).val = locus C w.val := rfl

theorem classification_mem (hs : RowType C s 0) (O : orbits C) (T : Module.End ℂ V) :
    T ∈ O.val ↔ T ∈ C.p ∧ IsNilpotent T ∧ pair C T = (classification hs O).val.val := by
  have h : locus C (classification hs O).val = O.val :=
    congrArg Subtype.val ((classification hs).symm_apply_apply O)
  exact Set.ext_iff.mp h.symm T

end Signed

end BMSZ.Moment
