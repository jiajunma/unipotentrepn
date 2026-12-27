import CombUnipotent.Analysis.FormCompletion
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# The two radicals in (6.9) and uniform bounds on the quotient

One quotient seminorm in each variable suffices for the entire translated
family. No choice of a continuous section is required.
-/

noncomputable section
namespace BMSZ.Analysis

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- All representatives generate a quotient. Their costs are measured upstairs. -/
def quotientGenerators (L : Submodule ℂ E) (p : Seminorm ℂ E) : Generators E (E ⧸ L) where
  vec := L.mkQ
  weight := p
  nonneg := apply_nonneg p
  generate _ _ h _ x := by
    obtain ⟨a, rfl⟩ := L.mkQ_surjective x
    exact h a

def quotientGauge (L : Submodule ℂ E) (p : Seminorm ℂ E) : Seminorm ℂ (E ⧸ L) :=
  (quotientGenerators L p).gauge

theorem quotientGauge_mk (L : Submodule ℂ E) (p : Seminorm ℂ E) (x : E) :
    quotientGauge L p (L.mkQ x) ≤ p x :=
  (quotientGenerators L p).gauge_vec x

theorem continuous_quotientGauge [TopologicalSpace E] [IsTopologicalAddGroup E]
    (L : Submodule ℂ E) {p : Seminorm ℂ E} (hp : Continuous p) :
    Continuous (quotientGauge L p) := by
  rw [L.isQuotientMap_mkQ.continuous_iff]
  exact Seminorm.continuous_of_le (p := (quotientGauge L p).comp L.mkQ)
    hp (quotientGauge_mk L p)

theorem quotient_bound {L : Submodule ℂ E} {R : Submodule ℂ F}
    (B : Pairing (E ⧸ L) (F ⧸ R)) {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ x y, ‖B (L.mkQ x) (R.mkQ y)‖ ≤ C * p x * q y)
    (z w) : ‖B z w‖ ≤ C * quotientGauge L p z * quotientGauge R q w :=
  (quotientGenerators L p).bilinear (quotientGenerators R q) B hc h z w

namespace Pairing

variable (A : Pairing E F)

/-- The pairing between the two quotients. -/
def reduce : Pairing (E ⧸ A.ker) (F ⧸ A.flip.ker) :=
  A.liftQ₂ A.ker A.flip.ker le_rfl le_rfl

@[simp] theorem reduce_mk (x y) : reduce A (A.ker.mkQ x) (A.flip.ker.mkQ y) = A x y := rfl

theorem reduce_left (x) (hx : ∀ y, reduce A x y = 0) : x = 0 := by
  obtain ⟨u, rfl⟩ := A.ker.mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero A.ker).mpr
  exact LinearMap.ext fun v ↦ hx (A.flip.ker.mkQ v)

theorem reduce_right (y) (hy : ∀ x, reduce A x y = 0) : y = 0 := by
  obtain ⟨v, rfl⟩ := A.flip.ker.mkQ_surjective y
  apply (Submodule.Quotient.mk_eq_zero A.flip.ker).mpr
  exact LinearMap.ext fun u ↦ hy (A.ker.mkQ u)

/-- The identity between the two ways of translating the coefficient. -/
def Adjoint (L : E →ₗ[ℂ] E) (R : F →ₗ[ℂ] F) : Prop := ∀ x y, A (L x) y = A x (R y)

variable {A} {L : E →ₗ[ℂ] E} {R : F →ₗ[ℂ] F}

theorem Adjoint.stable (h : Adjoint A L R) : A.ker ≤ A.ker.comap L := by
  intro x hx
  change A (L x) = 0
  exact LinearMap.ext fun y ↦ (h x y).trans (congrArg (fun f : F →ₗ[ℂ] ℂ ↦ f (R y))
    (show A x = 0 from hx))

def Adjoint.action (h : Adjoint A L R) : (E ⧸ A.ker) →ₗ[ℂ] (E ⧸ A.ker) :=
  A.ker.mapQ A.ker L h.stable

@[simp] theorem Adjoint.action_mk (h : Adjoint A L R) (x : E) :
    h.action (A.ker.mkQ x) = A.ker.mkQ (L x) := rfl

theorem Adjoint.bound (h : Adjoint A L R)
    {p : Seminorm ℂ E} {q : Seminorm ℂ F} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x y, ‖A (L x) y‖ ≤ C * p x * q y) (z w) :
    ‖reduce A (h.action z) w‖ ≤ C * quotientGauge A.ker p z * quotientGauge A.flip.ker q w :=
  quotient_bound ((reduce A).comp h.action) hc hb z w

variable [TopologicalSpace E] [TopologicalSpace F]

theorem closed_kernel (hc : Continuous fun z : E × F ↦ A z.1 z.2) : IsClosed (A.ker : Set E) := by
  have he : (A.ker : Set E) = ⋂ y, {x | A x y = 0} := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
      Set.mem_iInter, Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun y ↦ isClosed_eq (hc.comp
    (continuous_id.prodMk (continuous_const (y := y)))) continuous_const

theorem continuous_reduce [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (hc : Continuous fun z : E × F ↦ A z.1 z.2) :
    Continuous fun z : (E ⧸ A.ker) × (F ⧸ A.flip.ker) ↦ reduce A z.1 z.2 := by
  have hprod := (A.ker.isOpenMap_mkQ.prodMap A.flip.ker.isOpenMap_mkQ).isQuotientMap
    (A.ker.isQuotientMap_mkQ.continuous.prodMap A.flip.ker.isQuotientMap_mkQ.continuous)
    (A.ker.mkQ_surjective.prodMap A.flip.ker.mkQ_surjective)
  exact hprod.continuous_iff.mpr hc

omit [TopologicalSpace F] in
theorem Adjoint.continuous_action (h : Adjoint A L R) (hL : Continuous L) :
    Continuous h.action := by
  rw [A.ker.isQuotientMap_mkQ.continuous_iff]
  exact A.ker.isQuotientMap_mkQ.continuous.comp hL

end Pairing
end BMSZ.Analysis
