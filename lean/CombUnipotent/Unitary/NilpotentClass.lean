import CombUnipotent.Unitary.HermitianRoot

/-! # Signed diagrams classify self-adjoint nilpotents up to unitary conjugacy -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Isometry
open Hermitian
open Jordan HalfFlag
variable {n m : ℕ} {f : V ≃ₗ[ℂ] W} {L : Module.End ℂ V}

/-- Simultaneous equivalence of the Hermitian form and the operator.
For the same form on both sides this is unitary conjugacy. -/
def Related (Q : Hermitian V) (R : Hermitian W)
    (T : Module.End ℂ V) (N : Module.End ℂ W) : Prop :=
  ∃ f, Preserves Q R f ∧ ∀ x, N (f x) = f (T x)

theorem Preserves.powers (h : Preserves Q R f) (X : Adjoint Q T) (Y : Adjoint R N)
    (hf : ∀ x, N (f x) = f (T x)) (n : ℕ) : Preserves (X.form n) (Y.form n) f := by
  intro x y
  have he : (N^n) (f x) = f ((T^n) x) :=
    intertwine_pow (f := f.toLinearMap) hf n x
  rw [Y.form_apply,he,h,X.form_apply]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Related.pair (h : Related Q R T N) (X : Adjoint Q T) (Y : Adjoint R N)
    (n : ℕ) : X.pair n = Y.pair n := by
  obtain ⟨f,hf,he⟩ := h
  apply (hf.powers X Y he n).indices
  intro x
  have hw : (N^(n+1)) (f x) = f ((T^(n+1)) x) :=
    intertwine_pow (f := f.toLinearMap) he _ x
  rw [mem_ker,mem_ker,hw,map_eq_zero_iff f f.injective]

theorem Related.read (h : Related Q R T N) (X : Adjoint Q T) (Y : Adjoint R N)
    (m : ℕ) : X.read m = Y.read m := by
  suffices ∀ i, X.readFrom i m = Y.readFrom i m from this 0
  induction m with
  | zero => exact fun i ↦ rfl
  | succ m ih =>
    intro i
    rw [Adjoint.readFrom,Adjoint.readFrom,h.pair X Y,ih]

theorem nilpotent_iff (X : Adjoint Q T) (Y : Adjoint R N)
    (ht : T^m = 0) (hn : N^m = 0) :
    Related Q R T N ↔ X.read m = Y.read m := by
  refine ⟨fun h ↦ h.read X Y m,fun he ↦ ?_⟩
  obtain ⟨_,⟨p⟩⟩ := of_read X Y ht hn he
  exact adjust X Y p ht

theorem classified {xs : DualPart} (X : Adjoint Q T) (Y : Adjoint R N)
    (ht : HasColumns T xs) (hn : HasColumns N xs) :
    Related Q R T N ↔ X.read xs.length = Y.read xs.length :=
  nilpotent_iff X Y ht.kill hn.kill

end Isometry

end BMSZ.TypeA.Induction
