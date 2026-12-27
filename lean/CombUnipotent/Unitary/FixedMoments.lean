import CombUnipotent.Unitary.StandardForm
import CombUnipotent.Unitary.IncidenceCriterion

/-! # Matching two prescribed matrices by one ordinary tensor -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

open scoped TensorProduct
namespace Moment
variable {a : ℕ} {xs : DualPart}

theorem change_small {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ W]
    {P : Hermitian U} {L : Module.End ℂ U}
    {A : U →ₗ⋆[ℂ] V} {B : V →ₗ⋆[ℂ] U}
    (h : Moment Q P A B T L) (he : Isometry.Related P R L N) (Y : Adjoint R N) :
    ∃ z : V ⊗[ℂ] W, top Q R z = T ∧ bottom Q R z = N := by
  obtain ⟨f,hf,hc⟩ := he
  apply tensor_pair Q R (A := A.comp f.symm.toLinearMap)
    (B := f.toLinearMap.comp B) Y
  constructor
  · intro x y
    obtain ⟨y,rfl⟩ := f.surjective y
    change Q.B (A (f.symm (f y))) x = R.B (f (B x)) (f y)
    rw [f.symm_apply_apply,hf,h.adj]
  · intro x
    change T x = A (f.symm (f (B x)))
    rw [f.symm_apply_apply,h.large]
  · intro y
    obtain ⟨y,rfl⟩ := f.surjective y
    change N (f y) = f (B (A (f.symm (f y))))
    rw [f.symm_apply_apply,hc,h.small]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem fixed (X : Adjoint Q T) (Y : Adjoint R N)
    (ht : HasColumns T (a::xs)) (hn : HasColumns N xs) :
    (∃ z : V ⊗[ℂ] W, top Q R z = T ∧ bottom Q R z = N) ↔
      (X.read (a::xs).length).tail = Y.read xs.length := by
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact (moments Q R z).descent X Y ht hn
  · intro he
    obtain ⟨P,A,B,h,Z⟩ := factor X
    have hd : finrank ℂ (range T) = xs.sum := by
      have h₁ := ht 1
      rw [powerRank,pow_one] at h₁
      exact h₁
    apply h.change_small _ Y
    rw [Isometry.classified Z Y (h.source_columns X Z ht hd) hn,← h.signed_source X Z ht hd,he]

/-- Match both given matrices, without changing either underlying space. -/
def Hit (c : Bool) (Q : Hermitian V) (R : Hermitian W)
    (T : Module.End ℂ V) (N : Module.End ℂ W) : Prop :=
  ∃ z : V ⊗[ℂ] W, top Q R z = T ∧ bottom Q R z = if c then N else -N

theorem hit_iff (c : Bool) (X : Adjoint Q T) (Y : Adjoint R N)
    (ht : HasColumns T (a::xs)) (hn : HasColumns N xs) :
    Hit c Q R T N ↔ Profile.source c (X.read (a::xs).length) = Y.read xs.length := by
  cases c
  · change (∃ z, top Q R z = T ∧ bottom Q R z = -N) ↔
      oppose (X.read (a::xs).length).tail = Y.read xs.length
    rw [fixed X Y.neg ht (columns_neg hn),Y.neg_read hn]
    exact ⟨fun h ↦ (congrArg oppose h).trans (oppose_twice _),
      fun h ↦ (oppose_twice _).symm.trans (congrArg oppose h)⟩
  · exact fixed X Y ht hn

end Moment

end BMSZ.TypeA.Induction
