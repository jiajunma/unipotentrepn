import CombUnipotent.Cartans.RealMatrixSpCentralizer

/-! # Classifying actual Cartan subgroups via the generic spectrum -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

variable [FiniteDimensional ℂ V] [Fintype A] {B : Chart t s r A}

namespace Position
variable (p : Position C H B)

omit [FiniteDimensional ℂ V] in
theorem pull : H = B.pullGroup p.P := by
  apply Subgroup.ext
  intro g
  rw [p.member,B.pull_iff]

include p in
theorem isCartan : IsCartan C H := by
  rw [p.pull]
  exact B.pull_cartan _

include p in
theorem signature : C.gradingSignature = B.space.gradingSignature :=
  (isometry_iff (C := C) (E := B.space) p.he p.hd).mp ⟨p.P⟩

end Position

theorem Chart.occurs (B : Chart t s r A) (he : C.ε = B.ε) (hd : C.d = B.d) :
    (∃ H, IsCartan C H ∧ Nonempty (Position C H B)) ↔
      C.gradingSignature = B.space.gradingSignature := by
  constructor
  · rintro ⟨H,_,⟨p⟩⟩
    exact p.signature
  · intro hs
    obtain ⟨P⟩ := (isometry_iff (C := C) (E := B.space) he hd).mpr hs
    exact ⟨_,B.pull_cartan P,⟨B.pullPosition P he hd⟩⟩

theorem cartan_iff (h : Even (finrank ℂ V)) :
    IsCartan C H ↔ ∃ (t s r a : ℕ) (B : Chart t s r (Fin a)), Nonempty (Position C H B) := by
  constructor
  · rintro ⟨F,hi,hr⟩
    obtain ⟨R,_,hR⟩ := F.generic_centralizer hi hr
    rw [hR]
    exact ⟨_,_,_,_,_,⟨(R.layout h).position⟩⟩
  · rintro ⟨_,_,_,_,_,⟨p⟩⟩
    exact p.isCartan

end BMSZ.Counting.RealMatrix.Standard
