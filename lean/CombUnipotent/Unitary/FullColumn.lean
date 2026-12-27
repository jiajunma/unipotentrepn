import CombUnipotent.Unitary.MomentTrace
import CombUnipotent.Unitary.Negate

/-! # The smaller Jordan type is forced by the larger one and the source dimension -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

variable {A : W →ₗ⋆[ℂ] V} {B : V →ₗ⋆[ℂ] W}
namespace Moment
variable (h : Moment Q R A B T N) (X : Adjoint Q T) (Y : Adjoint R N)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {a : ℕ} {xs : DualPart}

include h X Y in
theorem source_columns (ht : HasColumns T (a::xs)) (hd : finrank ℂ W = xs.sum) :
    HasColumns N xs := by
  have hs : Function.Surjective B := h.surjective (by
    have h₁ := ht 1
    rw [powerRank,pow_one] at h₁
    exact h₁.trans hd.symm)
  intro i
  rw [← Y.total_size,← h.indices X Y hs, X.total_size,ht]
  rfl

include h in
theorem signed_source (ht : HasColumns T (a::xs)) (hd : finrank ℂ W = xs.sum) :
    (X.read (a::xs).length).tail = Y.read xs.length :=
  h.descent X Y ht (h.source_columns X Y ht hd)

include h in
theorem opposite_source (ht : HasColumns T (a::xs)) (hd : finrank ℂ W = xs.sum) :
    Y.neg.read xs.length = oppose (X.read (a::xs).length).tail := by
  rw [Y.neg_read (h.source_columns X Y ht hd),h.signed_source X Y ht hd]

end Moment

end BMSZ.TypeA.Induction
