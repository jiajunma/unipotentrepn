import CombUnipotent.CountingProof.QuaternionicCount
import CombUnipotent.Orbit.RealClasses
import CombUnipotent.Orbit.QuaternionicDeterminant

/-! # Counting quaternionic matrix orbits at a fixed real form -/

noncomputable section

namespace Quaternionic
open BMSZ BMSZ.Orbit BMSZ.Orbit.SYD DualPart
open BMSZ.Analysis (Kind)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : Kind} {dp xs : DualPart}
  {A : Type} {f : A → SYD} {p : A → Signs}

namespace Corresponds
variable (h : Corresponds s xs f p)

def signsAt (z : Signs) : {t // p t = z} ≃ SignedAt s xs z :=
  Equiv.ofBijective (fun t ↦ ⟨point (f t.val),f t.val,(h.valid _).1,(h.valid _).2,
    (h.signature _).trans t.property,rfl⟩) (by
      constructor
      · intro t u he
        exact Subtype.ext (h.inj (congrArg Subtype.val he))
      · rintro ⟨_,E,ht,hc,hz,rfl⟩
        obtain ⟨t,he⟩ := h.onto E ht hc
        exact ⟨⟨t,(h.signature t).symm.trans ((fc_sig_congr he).2.trans hz)⟩,Subtype.ext he⟩)

/-- The matrix class indexed by a painting has precisely the
signed multiplicities read from this painting. -/
def orbits (hs : RowType C s 0) :
    {t // p t = C.gradingSignature} ≃ RealClasses C xs :=
  (h.signsAt C.gradingSignature).trans (RealClasses.classification hs xs).symm

theorem orbit_label (hs : RowType C s 0) (t : {t // p t = C.gradingSignature}) :
    RealClasses.label (h.orbits hs t) = point (f t.val) := by
  rw [← RealClasses.classification_label hs,orbits,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

end Corresponds

theorem real_class_C (h : OrbitInput dp .C) (hs : RowType C .Cstar 0) :
    Finite (RealClasses C (bvCols dp .C)) ∧
    Nat.card (RealClasses C (bvCols dp .C)) = denseC dp C.gradingSignature := by
  let e := (fixed_C h).orbits hs
  refine ⟨Finite.of_equiv _ e,?_⟩
  exact (Nat.card_congr e.symm).trans ((countC_eq h _).trans (countC_dense _ _))

theorem real_class_D (h : OrbitInput dp .D) (hs : RowType C .Dstar 0) :
    Finite (RealClasses C (bvCols dp .D)) ∧
    Nat.card (RealClasses C (bvCols dp .D)) = countD dp C.gradingSignature := by
  let e := (fixed_D h).orbits hs
  exact ⟨Finite.of_equiv _ e,(Nat.card_congr e.symm).trans (countD_eq h _)⟩

/-- For both quaternionic forms the full real isometry relation
already uses only determinant-one elements. -/
theorem special_iff (hs : RowType C s 0) (hq : quaternionic s)
    (x y : RealMatrices C xs) : x.Same y ↔
    ∃ g ∈ C.realGroup, LinearMap.det g.toLinearMap = 1 ∧ ∀ v, y.val (g v) = g (x.val v) := by
  have hj : C.ε*C.d = -1 := hs.square.trans (ite_eq_left hq)
  exact ⟨fun ⟨g,hg,ha⟩ ↦ ⟨g,hg,det_quaternionic hj hg,ha⟩,fun ⟨g,hg,_,ha⟩ ↦ ⟨g,hg,ha⟩⟩

end Quaternionic
