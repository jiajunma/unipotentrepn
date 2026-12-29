import CombUnipotent.AC.RelativeBracket
import CombUnipotent.AC.TraceRelations

/-! # The first relative cokernel is the full polynomial lift -/

noncomputable section

namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized OrbitFibre Relative Representation
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

namespace Model

variable (M : HC s X)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (hs : ClassicalCover s)

def relative
    (h : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (c : ClassicalCover s) : Operators G Q.p (Pol ι ⊗[ℂ] X) :=
  pair (Z.sourceHC c h) M

theorem relative_compact (g : G) (p : Pol ι) (x : X) :
    (Z.relative M hv hs).coeff g (p ⊗ₜ[ℂ] x) = a g p ⊗ₜ[ℂ] M.K g x := rfl

theorem relative_lie (B : Q.p) (p : Pol ι) (x : X) :
    (Z.relative M hv hs).act B (p ⊗ₜ[ℂ] x) =
      Z.omega (axis Q B) p ⊗ₜ[ℂ] x + p ⊗ₜ[ℂ] M.D (axis Q B) x := by
  rw [relative,pair_lie,Z.sourceHC_lie hv hs]

theorem relative_chain (u : (Z.relative M hv hs).C₂) :
    (Z.relative M hv hs).d₁ ((Z.relative M hv hs).d₂ u) = 0 :=
  Relative.chain (Z.sourceHC hs hv) M hs u

theorem relative_ker : Z.relations M ≤ (Z.relative M hv hs).q.ker := by
  rw [Z.trace_relations M hv hs]
  apply Submodule.span_le.mpr
  rintro _ (⟨u,p,x,rfl⟩|⟨g,p,x,rfl⟩)
  · apply LinearMap.mem_ker.mpr
    have h := (Z.relative M hv hs).relation (traceDirection Q u) (p ⊗ₜ[ℂ] x)
    rw [Z.relative_lie] at h
    exact h
  apply LinearMap.mem_ker.mpr
  rw [map_sub,sub_eq_zero]
  exact (Z.relative M hv hs).compact g (p ⊗ₜ[ℂ] x)

/-- No irreducibility, length, orbit, or central sector restriction. -/
def relativeCokernel
    (h : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (c : ClassicalCover s) : (Z.relative M h c).Coker ≃ₗ[ℂ] Z.Full M :=
  (Z.relative M h c).comparison (Z.relations M)
    (by
      intro g u
      induction u using TensorProduct.inductionOn with
      | tmul p x => exact Z.compact_relation M g p x
      | add x y hx hy => rw [map_add,map_add,hx,hy,map_add])
    (by
      intro B u
      induction u using TensorProduct.inductionOn with
      | tmul p x =>
        rw [Z.relative_lie,map_add]
        exact Z.lie_relation M _ p x
      | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add])
    (Z.relative_ker M h c)

theorem relativeCokernel_apply (p : Pol ι) (x : X) :
    Z.relativeCokernel M hv hs ((Z.relative M hv hs).q (p ⊗ₜ[ℂ] x)) = Z.q M p x := rfl

end Model

end BMSZ.AC
