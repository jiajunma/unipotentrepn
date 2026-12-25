import CombUnipotent.Orbit.RealNilpotent
import CombUnipotent.Orbit.LiftTerms
import CombUnipotent.Orbit.HalfRank

/-! # Conjugacy classes of real matrices of a specified complex shape -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Analysis SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T U : Module.End ℂ V} {s : Kind} {xs : DualPart} {E : SYD}

theorem HasColumns.kill (hc : HasColumns T xs) : T^xs.length = 0 := by
  have he := hc xs.length
  rw [List.drop_length,List.sum_nil] at he
  exact range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)

theorem HasColumns.change (hc : HasColumns T (cols E)) (he : HasShape E xs) :
    HasColumns T xs := HalfFlag.of_height hc.nilpotent fun i ↦ (he i).symm.trans (hc.height i)

/-- The matrices are specified by powers and the equations for
B and J, independently of the signed diagram or a choice of cutoff. -/
abbrev RealMatrices (C : ClassicalSpace V) (xs : DualPart) :=
  {T : Module.End ℂ V // RealElement C T ∧ HasColumns T xs}

namespace RealMatrices

def Same (x y : RealMatrices C xs) :=
  ∃ f ∈ C.realGroup, ∀ v, y.val (f v) = f (x.val v)

def label (x : RealMatrices C xs) : Point := point (x.property.1.read xs.length)

theorem same_iff (x y : RealMatrices C xs) : x.Same y ↔ x.label = y.label :=
  real_orbit_iff x.property.1 y.property.1 x.property.2.kill y.property.2.kill

def classes (C : ClassicalSpace V) (xs : DualPart) : Setoid (RealMatrices C xs) where
  r := Same
  iseqv := {
    refl := fun x ↦ (same_iff x x).mpr rfl
    symm := fun {x y} h ↦ (same_iff y x).mpr ((same_iff x y).mp h).symm
    trans := fun {x y z} h k ↦ (same_iff x z).mpr (((same_iff x y).mp h).trans
      ((same_iff y z).mp k)) }

end RealMatrices

/-- The quotient for the full real group. -/
abbrev RealClasses (C : ClassicalSpace V) (xs : DualPart) :=
  Quotient (RealMatrices.classes C xs)

def SignedAt (s : Kind) (xs : DualPart) (z : Signs) : Set Point :=
  {v | ∃ E, Typed s E ∧ HasShape E xs ∧ sig E = z ∧ point E = v}

namespace RealClasses

def ofMatrix (h : RealElement C T) (hc : HasColumns T xs) : RealClasses C xs :=
  Quotient.mk _ ⟨T,h,hc⟩

def label : RealClasses C xs → Point := Quotient.lift RealMatrices.label
  (fun _ _ h ↦ (RealMatrices.same_iff _ _).mp h)

theorem ofMatrix_eq (h : RealElement C T) (hc : HasColumns T xs)
    (k : RealElement C U) (he : HasColumns U xs) :
    ofMatrix h hc = ofMatrix k he ↔ ∃ f ∈ C.realGroup, ∀ x, U (f x) = f (T x) :=
  Quotient.eq

theorem label_matrix (h : RealElement C T) (hc : HasColumns T xs) {l : ℕ} (hl : T^l = 0) :
    label (ofMatrix h hc) = point (h.read l) := by
  change point (h.read xs.length) = _
  exact point_eq.mpr (fun i ↦ (h.read_value hc.kill i).trans (h.read_value hl i).symm)

theorem injective : Function.Injective (label (C := C) (xs := xs)) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact fun he ↦ Quotient.sound ((RealMatrices.same_iff x y).mpr he)

theorem range (hs : RowType C s 0) (xs : DualPart) :
    Set.range (label (C := C) (xs := xs)) = SignedAt s xs C.gradingSignature := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨ht,hc,hz,_⟩ := x.prop.1.diagram_spec hs x.prop.2.kill
      exact ⟨_,ht,hc.unique x.prop.2,hz,rfl⟩
  · rintro ⟨E,ht,hc,hz,rfl⟩
    obtain ⟨T,h,hn,hr⟩ := ht.realize hs hz
    have he : HasColumns T (cols E) := hr ▸ h.read_columns hn
    exact ⟨ofMatrix h (he.change hc),(label_matrix _ _ hn).trans (congrArg point hr)⟩

/-- The orbit-to-diagram equivalence, including empty fibres. -/
def classification (hs : RowType C s 0) (xs : DualPart) :
    RealClasses C xs ≃ SignedAt s xs C.gradingSignature :=
  (Equiv.ofInjective label injective).trans (Equiv.subtypeEquivRight (Set.ext_iff.mp (range hs xs)))

theorem classification_label (hs : RowType C s 0) (x : RealClasses C xs) :
    (classification hs xs x).val = label x := rfl

end RealClasses
end BMSZ.Orbit
