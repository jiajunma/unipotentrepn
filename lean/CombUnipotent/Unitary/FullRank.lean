import CombUnipotent.Unitary.HomEquivalence

/-! # Full-rank Hom witnesses with the required two Whittaker parameters -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace HomModel
open scoped TensorProduct
open Moment

variable {xs : DualPart} {a : ℕ}

def Maximal (Q : Hermitian V) (R : Hermitian W) (T : Module.End ℂ V) (N : Module.End ℂ W) :
    Prop :=
  ∃ (b : RealBasis R) (L : W →ₗ[ℂ] V) (D : V →ₗ[ℂ] W), Function.Injective L ∧
    (∀ y x, -Complex.I * Q.B (L y) x = R.B y (D x)) ∧
    L.comp D = Complex.I • T ∧ D.comp L = twist R b (-Complex.I • N)

theorem injective [FiniteDimensional ℂ W] (Q : Hermitian V) (R : Hermitian W)
    (b : RealBasis R) (z : V ⊗[ℂ] W)
    (hd : finrank ℂ (range (top Q R z)) = finrank ℂ W) :
    Function.Injective (arrow R b z) := by
  have hs : range (top Q R z) ≤ range (arrow R b z) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨b.j (right Q z x),by simp [arrow,b.twice,top]⟩
  have hh := Submodule.finrank_mono hs
  have hr := (arrow R b z).finrank_range_add_finrank_ker
  rw [← ker_eq_bot,← Submodule.finrank_eq_zero]
  omega

theorem maximal [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (ht : HasColumns T (a::xs)) (hn : HasColumns N xs)
    (hr : Isometry.Regular R) (h : Hit true Q R T N) : Maximal Q R T N := by
  change ∃ z, top Q R z = T ∧ bottom Q R z = N at h
  obtain ⟨z,rfl,rfl⟩ := h
  obtain ⟨b⟩ := exists_real_basis hr
  refine ⟨b,arrow R b z,adj Q R b z,injective Q R b z ?_,adjoint Q R b z,
    target Q R b z,source Q R b z⟩
  have he := ht 1
  rw [powerRank,pow_one] at he
  exact he.trans hn.size

end HomModel

end BMSZ.TypeA.Induction
