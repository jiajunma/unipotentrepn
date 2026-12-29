import CombUnipotent.Annihilator.OrbitShift
import CombUnipotent.Annihilator.Coherent

/-! # Two virtual shifts and injectivity of evaluation on coherent families -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall RealTorus.Coherent Module
open scoped Classical

variable {G H L V : Type} [Group G] [AddCommGroup L] [Group H] [Fintype H]
  [AddCommGroup V] [Module ℂ V]
  {A : Coset G L} {ρ : Representation ℂ G V} {P : Chart A ρ}

/-- Use the full space of solutions of the tensor equations. -/
def chart {S : RealTorus.Coherent.System L V} (w : S.Invariant A) :
    Chart A (RealTorus.Coherent.System.continuation w) where
  U := V
  equations := S
  stable := w
  equiv := Representation.Equiv.refl _

/-- The preimage of a coefficient subspace under *every* evaluation. -/
def families (P : Chart A ρ) (U : Submodule ℂ P.U) : Submodule ℂ V :=
  ⨅ ν, U.comap (P.value ν)

theorem mem_families (U : Submodule ℂ P.U) (x : V) :
    x ∈ families P U ↔ ∀ ν, P.value ν x ∈ U := Submodule.mem_iInf _

theorem families_stable (U : Submodule ℂ P.U) (g : G) :
    ∀ x ∈ families P U, ρ g x ∈ families P U := by
  intro x hx
  refine (mem_families _ _).mpr fun ν ↦ ?_
  rw [Chart.action]
  exact (mem_families _ _).mp hx _

/-- Tensor-character and central-projection data, independent of AV. -/
structure Shifts (P : Chart A ρ) (B : Weights A H) where
  d : L
  ray : B.Ray d
  orbit (δ : L) : Virtual P (B.orbit δ)
  projection (ν : L) : BlockProjection P ν

namespace Shifts
variable {B : Weights A H} (T : Shifts P B) (U : Submodule ℂ P.U)
  (ht : ∀ F, ∀ z ∈ U, P.equations.tensor F z ∈ U)
  (hp : ∀ ν, ∀ z ∈ U, (T.projection ν).pr z ∈ U)
include T ht hp

theorem forward {μ η : L} (h : B.Separates μ η) {x : V} (hx : P.value η x ∈ U) :
    P.value μ x ∈ U := by
  have he := (T.orbit (A.act 1 μ - η)).isolate (T.projection μ) η 1 (B.self _)
    (fun w _ hβ e ↦ B.forward h 1 w hβ e) x
  simp only [A.one] at he
  rw [← he]
  exact hp _ _ ((T.orbit _).preserves U ht hx)

theorem backward {μ η : L} (h : B.Separates μ η) (reg : Function.Injective fun u ↦ A.act u μ)
    {x : V} (hx : P.value μ x ∈ U) : P.value η x ∈ U := by
  have hit : A.act (1 : G) η - μ ∈ B.orbit (η - A.act 1 μ) := by
    rw [A.one,A.one]
    exact B.self _
  have he := (T.orbit _).isolate (T.projection η) μ 1 hit (fun w _ hβ e ↦ by
    simpa only [inv_one] using B.backward h reg 1 w hβ e) x
  simp only [A.one] at he
  rw [← he]
  exact hp _ _ ((T.orbit _).preserves U ht hx)

theorem all_iff [Finite G] {μ : L} (reg : Function.Injective fun u ↦ A.act u μ) (x : V) :
    x ∈ families P U ↔ P.value μ x ∈ U := by
  refine ⟨fun hx ↦ (mem_families _ _).mp hx μ, fun hx ↦ (mem_families _ _).mpr fun ν ↦ ?_⟩
  obtain ⟨n,hμ,hν⟩ := B.common μ μ ν T.d T.ray
  exact T.forward U ht hp hν (T.backward U ht hp hμ reg hx)

omit ht hp in
/-- The uniqueness part of regular evaluation follows from the orbit sums. -/
theorem injective [Finite G] {μ : L} (reg : Function.Injective fun u ↦ A.act u μ) :
    Function.Injective (P.value μ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hz := (T.all_iff ⊥ (fun F z h ↦ by
    rw [show z = 0 from h,map_zero]; exact Submodule.zero_mem _)
    (fun ν z h ↦ by rw [show z = 0 from h,map_zero]; exact Submodule.zero_mem _)
    reg x).mpr hx
  exact P.ext fun ν ↦ by rw [map_zero]; exact (mem_families _ _).mp hz ν

end Shifts

end BMSZ.Counting.Continuation.AV
