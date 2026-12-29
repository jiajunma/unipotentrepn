import CombUnipotent.Analysis.HeisenbergExtension
import CombUnipotent.Analysis.NativeOscillator
import CombUnipotent.Analysis.PositiveCanonical

/-!
# The semidirect product for the classical dual pair

The group action is defined from the projections and the adapted real
basis. The operators on the Schwartz space enter only after this action
has been fixed.
-/

noncomputable section
namespace BMSZ.Analysis
open Heisenberg SemidirectProduct Symplectic Symplectic.Two

variable {G H : Type*} [Group G] [Group H] {l : ℕ}

section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
    {h : C.IsHoweDual D} (F : Adapted (C.howeSpace D h) l)
    (p : G →* C.realGroup) (q : H →* D.realGroup)

/-- The map on the normal factor induced by `X ↦ q(g') X p(g)⁻¹`. -/
def Symplectic.Adapted.heisenbergAction : (G × H) →* MulAut (Point l) where
  toFun g := (F.canonical (pair h (p g.1) (q g.2)) (action_sign h)).sym
  map_one' := by
    apply MulEquiv.ext
    intro a
    obtain ⟨x,z,rfl⟩ := point_surj a
    change (F.canonical (pair h (p 1) (q 1)) (action_sign h)).point (point x z) = point x z
    rw [F.canonical_point,map_one,map_one]
    exact congrArg (fun y ↦ point y z) (F.injective ((F.act_vec _ x).trans rfl))
  map_mul' g k := by
    apply MulEquiv.ext
    intro a
    obtain ⟨x,z,rfl⟩ := point_surj a
    change (F.canonical (pair h (p (g.1*k.1)) (q (g.2*k.2))) (action_sign h)).point (point x z) =
      (F.canonical (pair h (p g.1) (q g.2)) (action_sign h)).point
        ((F.canonical (pair h (p k.1) (q k.2)) (action_sign h)).point (point x z))
    rw [F.canonical_point,F.canonical_point,F.canonical_point,map_mul,map_mul,pair_mul,F.act_mul]

theorem Symplectic.Adapted.heisenbergAction_point (g : G × H) (x : Phase l) (z : ℝ) :
    F.heisenbergAction p q g (point x z) = point (F.act (pair h (p g.1) (q g.2)) x) z :=
  F.canonical_point _ _ _ _

end

variable [TopologicalSpace G] [TopologicalSpace H]

def Heisenberg.Oscillator.operators (B : Oscillator G l) :
    G →* (Model l ≃L[ℂ] Model l) where
  toFun g := (B.atPoint g).op
  map_one' := ContinuousLinearEquiv.ext (funext B.one)
  map_mul' g k := ContinuousLinearEquiv.ext (funext (B.mul g k))

namespace SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

abbrev motion := P.model.basis.heisenbergAction S.native.defining.data.rep A.native.defining.data.rep

abbrev compactPair :=
  (Kernel.compact S.native.defining.data.rep).prod (Kernel.compact A.native.defining.data.rep)

theorem covariant : Extension.Covariant P.motion P.ω.operators := by
  intro g a u
  obtain ⟨x,z,rfl⟩ := point_surj a
  exact ((P.ω.atPoint g).cov (point x z) u).trans (by
    rw [P.model.implements g x z,motion,Adapted.heisenbergAction_point]; rfl)

/-- The corrected compact character selects exactly one continuous-linear
extension, even if no isometry property is required of the competitors. -/
theorem unique_extension :
    ∃! σ : Point P.dim ⋊[P.motion] (S.G × A.G) →* (Model P.dim ≃L[ℂ] Model P.dim),
      σ.comp inl = Heisenberg.schrodinger P.dim ∧ ∀ k ∈ compactPair (S := S) (A := A),
        σ (inr k) (Vacuum.vector P.dim) =
          zeta P.target.standard.line P.source.standard.line k.1 k.2 • Vacuum.vector P.dim :=
  Extension.unique P.covariant
    ((Kernel.determines_of_surjective _ S.onto).prod (Kernel.determines_of_surjective _ A.onto))
    (vector_nonzero P.dim) _ (fun k hk ↦ P.normalized k.1 hk.1 k.2 hk.2)

/-- A concrete extension on the given Schwartz space. -/
def extended : Point P.dim ⋊[P.motion] (S.G × A.G) →* (Model P.dim ≃L[ℂ] Model P.dim) :=
  Extension.extend P.covariant

theorem extended_apply (a : Point P.dim ⋊[P.motion] (S.G × A.G)) (u : Model P.dim) :
    P.extended a u = Heisenberg.rho a.left ((P.ω.atPoint a.right).op u) := rfl

theorem extended_unitary (a : Point P.dim ⋊[P.motion] (S.G × A.G)) (u v : Model P.dim) :
    Heisenberg.pairing (P.extended a u) (P.extended a v) = Heisenberg.pairing u v := by
  rw [extended_apply,extended_apply,rho_unitary,(P.ω.atPoint a.right).iso]

theorem extended_irreducible :
    Positive.Irreducible (fun a ↦ (P.extended a).toLinearEquiv.toLinearMap) := by
  intro U hU hi
  apply Heisenberg.irreducible U hU
  intro a u hu
  have h : P.extended (inl a) u ∈ U := hi _ u hu
  rw [extended_apply,left_inl,right_inl,P.ω.one] at h
  exact h

/-- The condition can equivalently be imposed on the entire common kernel. -/
theorem vacuum_unique_extension :
    ∃! σ : Point P.dim ⋊[P.motion] (S.G × A.G) →* (Model P.dim ≃L[ℂ] Model P.dim),
      σ.comp inl = Heisenberg.schrodinger P.dim ∧
        ∀ k ∈ compactPair (S := S) (A := A), ∀ u ∈ vacuumLine P.dim,
          σ (inr k) u = zeta P.target.standard.line P.source.standard.line k.1 k.2 • u := by
  obtain ⟨σ,⟨hl,hr⟩,hu⟩ := P.unique_extension
  refine ⟨σ,⟨hl,fun k hk u hv ↦ ?_⟩,fun τ h ↦ hu τ ⟨h.1,fun k hk ↦ h.2 k hk _ ?_⟩⟩
  · rw [vacuumLine_eq,Submodule.mem_span_singleton] at hv
    obtain ⟨c,rfl⟩ := hv
    rw [map_smul,hr k hk,smul_comm c]
  · rw [vacuumLine_eq]
    exact Submodule.subset_span (Set.mem_singleton _)

end SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
end BMSZ.Analysis
