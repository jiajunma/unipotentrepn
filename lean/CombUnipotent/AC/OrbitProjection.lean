import CombUnipotent.AC.OrbitTests

/-! # Independent linear projections and the empty family of tests -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}



open MvPolynomial

theorem lt_of_dense {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {S : Set (Dual ℂ E)} {d : ℕ} (hne : S.Nonempty)
    (h : ∀ n (a : Fin n → E), DualSpace.Dense S a → n < d) : dim S < d := by
  have hd : 0 < d := by
    obtain ⟨ξ,hξ⟩ := hne
    refine h 0 Fin.elim0 fun p hp ↦ ?_
    apply MvPolynomial.funext
    intro z
    rw [show z = ⇑ξ ∘ (Fin.elim0 : Fin 0 → E) from funext fun i ↦ Fin.elim0 i]
    exact hp _ hξ
  have hu : dim S ≤ d-1 := dim_le.mpr fun n a ha ↦ by have := h n a ha; omega
  omega

variable {n : ℕ}

def test (a : Fin n → matrixLie Q) (x : Module.End ℂ V) : Fin n → ℂ :=
  ⇑(tracePoint Q x) ∘ a

theorem regular_test (a : Fin n → matrixLie Q) (i : Fin n) :
    (fun x ↦ test a x i) ∈ Zariski.functions (Module.End ℂ V) :=
  Zariski.linear ((LinearMap.trace ℂ V).comp ((LinearMap.mul ℂ _).flip (a i).val))

theorem test_iff {S : Set (Module.End ℂ V)} {a : Fin n → matrixLie Q} :
    DualSpace.Dense (tracePoint Q '' S) a ↔ Dominant S (test a) := by
  constructor
  · intro h p hp
    apply h
    rintro _ ⟨x,hx,rfl⟩
    exact hp x hx
  intro h p hp
  exact h p (fun x hx ↦ hp _ (Set.mem_image_of_mem _ hx))

theorem TestBound.dim_le [FiniteDimensional ℂ V] {S : Set (Module.End ℂ V)} {d : ℕ}
    (h : TestBound S d) :
    dim (tracePoint Q '' S) ≤ d :=
  DualSpace.dim_le.mpr fun n a ha ↦ h n (test a) (regular_test a) (test_iff.mp ha)

end BMSZ.AC.Boundary
