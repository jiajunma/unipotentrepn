import CombUnipotent.Analysis.PositiveCanonical

/-! # Continuity of the two auxiliary Heisenberg motions from the matrix topology -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Heisenberg ClassicalSpace CompactFrame
open scoped InnerProductSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {l : ℕ}

namespace Adapted

variable {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}

theorem coordinates_continuous (hn : M.Native) (ψ : End ℂ V →ₗ[ℂ] CPhase l) :
    Continuous fun g ↦ realPart (ψ (M.rep g).val.toLinearMap) := by
  let R := (LinearMap.toMatrix C.polarBasis C.polarBasis).symm.toLinearMap
  let Q := realPart.comp ((ψ.comp R).restrictScalars ℝ)
  have he : (fun g ↦ realPart (ψ (M.rep g).val.toLinearMap)) = Q ∘ M.matrix := by
    funext g
    change _ = realPart (ψ ((LinearMap.toMatrix C.polarBasis C.polarBasis).symm
      ((LinearMap.toMatrix C.polarBasis C.polarBasis) (M.rep g).val.toLinearMap)))
    rw [LinearEquiv.symm_apply_apply]
  rw [he]
  exact Q.continuous_of_finiteDimensional.comp hn.continuous

omit [FiniteDimensional ℂ W] in
theorem first_continuous [IsTopologicalGroup G] (hn : M.Native)
    {h : C.IsHoweDual D} (F : Adapted (C.howeSpace D h) l) (x : Phase l) :
    Continuous fun g ↦ F.act (pair h (M.rep g) 1) x := by
  let A : End ℂ V →ₗ[ℂ] (V →ₗ[ℂ] W) := LinearMap.compRight _ (F.vec x)
  have hc := (coordinates_continuous hn (F.e.symm.toLinearMap.comp A)).comp continuous_inv
  simp only [Function.comp_def,map_inv] at hc
  exact hc

theorem last_continuous (hn : M.Native) {h : D.IsHoweDual C}
    (F : Adapted (D.howeSpace C h) l) (x : Phase l) :
    Continuous fun g ↦ F.act (pair h 1 (M.rep g)) x := by
  let A : End ℂ V →ₗ[ℂ] (W →ₗ[ℂ] V) := (LinearMap.llcomp ℂ W V V).flip (F.vec x)
  exact coordinates_continuous hn (F.e.symm.toLinearMap.comp A)

end Adapted
end BMSZ.Analysis.Symplectic
