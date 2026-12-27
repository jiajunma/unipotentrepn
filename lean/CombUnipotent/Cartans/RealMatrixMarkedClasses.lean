import CombUnipotent.Cartans.RealMatrixMarkedConjugacy

/-! # Conjugacy classes of oriented Cartan data and their type D cross action -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

variable {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

variable {ω : Volume C n}

def relation (ω : Volume C n) (e : B ⊕ G ≃ Merged t s r A)
    (o : Axis t s r A ≃ Fin n) : Setoid (Marked ω e o) where
  r := Related
  iseqv := ⟨fun _ ↦ (related_iff _ _).mpr rfl,
    fun h ↦ (related_iff _ _).mpr ((related_iff _ _).mp h).symm,
    fun h k ↦ (related_iff _ _).mpr (((related_iff _ _).mp h).trans ((related_iff _ _).mp k))⟩

abbrev Oriented (ω : Volume C n) (e : B ⊕ G ≃ Merged t s r A)
    (o : Axis t s r A ≃ Fin n) := Quotient (relation ω e o)

def classify : Oriented ω e o → Classes e o :=
  Quotient.lift (fun m ↦ point m.param) (fun _ _ ↦ (related_iff _ _).mp)

theorem classify_injective : Function.Injective (classify (ω := ω) (e := e) (o := o)) := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact Quotient.sound ((related_iff _ _).mpr h)

variable [FiniteDimensional ℂ V] (he : C.ε = 1) (hd : C.d = 1)
  (a : Place C H t s r A)

include he hd a in
theorem classify_surjective : Function.Surjective (classify (ω := ω) (e := e) (o := o)) := by
  rintro ⟨x⟩
  obtain ⟨m,rfl⟩ := realize_oriented he hd a ω x
  exact ⟨Quotient.mk _ m,rfl⟩

def classesEquiv (he : C.ε = 1) (hd : C.d = 1) (a : Place C H t s r A) :
    Oriented ω e o ≃ Classes e o :=
  Equiv.ofBijective classify ⟨classify_injective,classify_surjective he hd a⟩

end BMSZ.Counting.RealMatrix.TypeDModel
