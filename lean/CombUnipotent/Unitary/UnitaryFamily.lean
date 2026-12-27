import CombUnipotent.Unitary.UnitaryClasses

/-! # A fixed family of standard Hermitian spaces for an entire tower -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD

variable {t : PUP} {F E : SYD} {c : Bool} {xs : DualPart} {cv : Bool}

open Module

/-- One model for each signature. In particular every occurrence of
a given signature uses the same Hermitian form. -/
structure Family where
  V : Signs → Type
  [add : ∀ z, AddCommGroup (V z)]
  [mod : ∀ z, Module ℂ (V z)]
  [finite : ∀ z, FiniteDimensional ℂ (V z)]
  Q : ∀ z, Hermitian (V z)
  regular : ∀ z, Isometry.Regular (Q z)
  signature : ∀ z, (Q z).indices ⊤ = z

attribute [instance] Family.add Family.mod Family.finite

namespace Family

def standard : Family where
  V z := (String.basic z).V
  Q z := String.form (String.basic z)
  regular z := String.regular (String.basic z)
  signature z := ((zero_real (String.basic z).space).total_zero).trans (String.basic_signature z)

variable (A : Family)

abbrev space (t : PUP) := A.Q t.group.2
abbrev Mat (t : PUP) := Representative (A.space t) t.shape

def read {t : PUP} (x : A.Mat t) := x.label.val.val

theorem signatures (x : A.Mat t) : sig (A.read x) = t.group.2 :=
  x.label.property.trans (A.signature _)

theorem columns (x : A.Mat t) : cols (A.read x) = t.shape.colLens := x.label.val.property

theorem any (hc : cols F = t.shape.colLens) (hs : sig F = t.group.2) :
    ∃ x : A.Mat t, A.read x = F := by
  obtain ⟨T,X,ht,he⟩ := Isometry.realize _ (A.regular _) hc
    (hs.trans (A.signature t.group.2).symm)
  exact ⟨⟨T,X,ht⟩,he⟩

theorem matrix (t : PUP) : ∃ x : A.Mat t, A.read x = t.signData :=
  A.any t.shape_eq t.signature_eq

theorem realizes (h : Path c t F) : ∃ x : A.Mat t, A.read x = F :=
  A.any (h.tracks.1.trans t.shape_eq) (h.tracks.signature.trans t.signature_eq)

end Family

end BMSZ.TypeA.Induction
