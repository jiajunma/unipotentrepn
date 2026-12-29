import CombUnipotent.Symmetric.MarkedLinearClassLift
import CombUnipotent.Symmetric.MarkedLinearClassTests

/-! # The real and quaternionic class parameters and their conjugacy quotient -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Roots _root_.BMSZ.Counting.Symmetric.Marked.Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n p : ℕ} {q : Bool} {W : Type} [AddCommGroup W] [Module ℂ W]

/-- The equations on the family refer to the actual circle subgroup and the root sums.
The frame signs are auxiliary. -/
structure LinearClassParameter (X : LinearData q W) (w : Fin n → ℤ) where
  x : Marked n
  B : Basis (Fin n) ℂ W
  frame : x.LinearFrame X B
  order : S n
  family : linearClassFamilies frame order w

namespace LinearClassParameter

variable {X : LinearData q W} {w : Fin n → ℤ}
  (P Q : LinearClassParameter X w)

def toScalar : LinearParameter X (q = true) w :=
  ⟨P.x, P.B, P.frame, P.order, linearClassEquiv P.frame P.order w P.family⟩

def ofScalar (T : LinearParameter X (q = true) w) : LinearClassParameter X w :=
  ⟨T.x, T.B, T.frame, T.family.1,
    (linearClassEquiv T.frame T.family.1 w).symm T.family.2⟩

theorem ofScalar_toScalar : ofScalar P.toScalar = P := by
  rcases P with ⟨x, B, f, a, Γ⟩
  exact congrArg (fun u ↦ (⟨x, B, f, a, u⟩ : LinearClassParameter X w))
    ((linearClassEquiv f a w).symm_apply_apply Γ)

theorem toScalar_ofScalar (T : LinearParameter X (q = true) w) :
    (ofScalar T).toScalar = T := by
  rcases T with ⟨x, B, f, a, γ⟩
  exact congrArg (fun u ↦ (⟨x, B, f, a, u⟩ : LinearParameter X (q = true) w))
    ((linearClassEquiv f a w).apply_symm_apply γ)

def scalarEquiv (X : LinearData q W) (w : Fin n → ℤ) :
    LinearClassParameter X w ≃ LinearParameter X (q = true) w :=
  ⟨toScalar, ofScalar, ofScalar_toScalar, toScalar_ofScalar⟩

def triple : ClassTriple n X.group.subtype :=
  ⟨P.B, P.order, linear_parameter_comm P.toScalar, P.family.val⟩

theorem class_at (ν : Fin n → ℤ) :
    P.triple.Γ ν = (FiniteIrrep.line (P.toScalar.triple.χ ν)).classOf :=
  linear_parameter_recover P.frame P.order P.family ν

theorem ofScalar_at (T : LinearParameter X (q = true) w) (ν : Fin n → ℤ) :
    (ofScalar T).triple.Γ ν = (FiniteIrrep.line (T.triple.χ ν)).classOf :=
  linear_parameter_line T ν

theorem triple_eq :
    P.triple = ClassTriple.ofLine P.toScalar.triple (linear_parameter_comm P.toScalar) :=
  congrArg (fun Γ ↦ ClassTriple.mk P.B P.order P.triple.comm Γ)
    (funext P.class_at)

theorem triple_scalar : P.triple.scalar = P.toScalar.triple := by
  rw [triple_eq, ClassTriple.scalar_ofLine]

def tag : Marked n := P.toScalar.tag

theorem conjugate_iff : P.triple.Conjugate Q.triple ↔ P.tag = Q.tag := by
  rw [P.triple_eq, Q.triple_eq]
  exact linear_parameter_lines_conjugate _ _ _ _

theorem range_iff [FiniteDimensional ℂ W] (X : LinearData q W)
    (hn : finrank ℂ W = n) (hw : Coset p w) (x : Marked n) :
    (∃ P : LinearClassParameter X w, P.tag = x) ↔ linearRange q x :=
  linear_parameter_image hn hw (scalarEquiv X w) (scalarEquiv X w).surjective x

def conjugacy (X : LinearData q W) (w : Fin n → ℤ) : Setoid (LinearClassParameter X w) :=
  parameterSetoid (fun P Q ↦ P.triple.Conjugate Q.triple) tag conjugate_iff

abbrev Classes (X : LinearData q W) (w : Fin n → ℤ) := Quotient (conjugacy X w)

def quotientEquiv [FiniteDimensional ℂ W] (X : LinearData q W) (hn : finrank ℂ W = n)
    (hw : Coset p w) : Classes X w ≃ {x : Marked n // linearRange q x} :=
  classEquiv _ _ conjugate_iff _ (range_iff X hn hw)

theorem quotientEquiv_mk [FiniteDimensional ℂ W] (hn : finrank ℂ W = n) (hw : Coset p w) :
    (quotientEquiv X hn hw (Quotient.mk _ P)).val = P.tag := rfl

end LinearClassParameter
end BMSZ.Counting.Symmetric.Marked.Cartan
