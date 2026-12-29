import CombUnipotent.Howe.FullDescend

/-!
# Kernel of a lifted quotient

The kernel is the closed span of pure tensor classes whose first
factor belongs to the old kernel. This part needs an open quotient,
without any representation length hypothesis.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Symplectic Heisenberg QuotientDual
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}
  (f : E →L[ℂ] F) (hf : ∀ g x, f (π g x) = σ g (f x))

variable [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousConstSMul ℂ F]
  (hs : Function.Surjective f) (ho : IsOpenMap f)
include hs ho

theorem fullMap_ker_le (M : Submodule ℂ (LiftSpace P.ω π)) (hc : IsClosed (M : Set (LiftSpace P.ω π)))
    (hk : ∀ x, f x = 0 → ∀ u, (differences P.ω π).mkQ (pureTensor x u) ∈ M) :
    (P.fullMap f hf).ker ≤ M := by
  have := Moment.separating_quotient hc
  intro z hz
  by_contra hn
  obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ)
    (show M.mkQ z ≠ 0 from mt (Submodule.Quotient.mk_eq_zero M).mp hn)
  have h (x) (hx : f x = 0) (u) :
      (L.comp M.mkQL) ((differences P.ω π).mkQ (pureTensor x u)) = 0 :=
    (congrArg L ((Submodule.Quotient.mk_eq_zero M).mpr (hk x hx u))).trans (map_zero L)
  obtain ⟨K,hK⟩ := P.fullMap_descend f hf (L.comp M.mkQL) hs ho h
  exact hL ((hK z).symm.trans ((congrArg K (show P.fullMap f hf z = 0 from hz)).trans (map_zero K)))

theorem fullMap_kernel :
    (P.fullMap f hf).ker = (Submodule.span ℂ {v | ∃ x, f x = 0 ∧ ∃ u,
      (differences P.ω π).mkQ (pureTensor x u) = v}).topologicalClosure := by
  have : T2Space (LiftSpace P.ω σ) := StarExact.full_t2 (P.diagonalSource σ)
  refine le_antisymm (P.fullMap_ker_le f hf hs ho _ (Submodule.isClosed_topologicalClosure _)
    (fun x hx u ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x,hx,u,rfl⟩))) ?_
  apply Submodule.topologicalClosure_minimal _ _ (P.fullMap f hf).isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,u,rfl⟩
  change P.fullMap f hf ((differences P.ω π).mkQ (pureTensor x u)) = 0
  rw [fullMap_pure,hx]
  change (differences P.ω σ).mkQ (CompletedTensor.pure 0 u) = 0
  rw [map_zero,LinearMap.zero_apply,map_zero]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
