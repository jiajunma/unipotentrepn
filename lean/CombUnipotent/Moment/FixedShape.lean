import CombUnipotent.Moment.Classification

/-! # The signed diagram correspondence on each complex shape -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open Analysis Mode
variable {s : Kind} {xs : DualPart} [FiniteDimensional ℂ V]

def atShape (xs : DualPart) : Set (Set (Module.End ℂ V)) :=
  {O | ∃ T ∈ C.p, HasColumns T xs ∧ graded.orbit C T = O}

theorem atShape_sub (xs : DualPart) : atShape C xs ⊆ orbits C := by
  rintro _ ⟨T,ht,hc,rfl⟩
  exact ⟨T,ht,hc.nilpotent,rfl⟩

variable {C}

theorem fixed_bijective (hs : RowType C s 0) (xs : DualPart) :
    Set.BijOn (locus C) (SignedAt s xs C.gradingSignature) (atShape C xs) := by
  have hm : Set.MapsTo (locus C) (SignedAt s xs C.gradingSignature) (atShape C xs) := by
    rintro _ ⟨E,h,hc,hz,rfl⟩
    obtain ⟨T,ht,r⟩ := Strings.realize hs h hz
    exact ⟨T,ht,(r.columns ht).change hc,(locus_eq C ht r).symm⟩
  refine ⟨hm,fun _ hx _ _ ↦ locus_injective C
    (orbits_nonempty C (atShape_sub C xs (hm hx))),?_⟩
  rintro _ ⟨T,ht,hc,rfl⟩
  have r := extract_reads C hc.kill
  exact ⟨_,⟨_,r.typed ht hs,(r.columns ht).unique hc,r.signature ht,rfl⟩,locus_eq C ht r⟩

def fixed (hs : RowType C s 0) (xs : DualPart) :
    atShape C xs ≃ SignedAt s xs C.gradingSignature :=
  (Equiv.ofBijective _ (fixed_bijective hs xs).bijective).symm

/-- Match a real orbit with the unique graded orbit having the same row
function. The two matrix normalizations are compared in Strings.same_rows. -/
def ofReal (hs : RowType C s 0) (xs : DualPart) :
    RealClasses C xs ≃ atShape C xs :=
  (RealClasses.classification hs xs).trans (fixed hs xs).symm

theorem ofReal_eq (hs : RowType C s 0) (O : RealClasses C xs) :
    (ofReal hs xs O).val = locus C O.label := rfl

theorem ofReal_mem (hs : RowType C s 0) (O : RealClasses C xs)
    {T : Module.End ℂ V} (ht : T ∈ C.p) {E : SYD} (r : Reads C T E) :
    T ∈ (ofReal hs xs O).val ↔ point E = O.label := by
  rw [ofReal_eq]
  have hh : pair C T = (point E).val := funext r.rows
  exact ⟨fun h ↦ Subtype.ext (hh.symm.trans h.2.2),
    fun he ↦ ⟨ht,r.nilpotent,hh.trans (congrArg Subtype.val he)⟩⟩

end Signed

end BMSZ.Moment
