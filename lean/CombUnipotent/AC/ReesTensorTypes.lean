import CombUnipotent.AC.ReesTensorMove
import CombUnipotent.AC.ReesTensorExpansion
import CombUnipotent.AC.ReesTensorGenerators
import CombUnipotent.AC.ReesTensorInverseImage
import CombUnipotent.AC.ReesTypeDescent

/-! # Compact multiplicities in a polynomial family with admissible coefficients
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module TensorProduct
open scoped TensorProduct Classical
open BMSZ.Analysis.SectionTen.HarishChandra

variable {G P M E : Type} [Group G] [CommRing P] [Algebra ℂ P] [IsNoetherianRing P]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup E] [Module ℂ E]

theorem tensor_types [Module P M] (u : G →* End ℂ E) (v : G →* End ℂ M)
    (ht : FiniteTypes u)
    (j : M →ₗ[ℂ] P ⊗[ℂ] E) (hj : Function.Injective j)
    (hP : ∀ p : P, ∀ x, j (p • x) = p • j x)
    (he : ∀ g x, j (v g x) = (u g).lTensor P (j x)) :
    typesOver P v := by
  let e : M →ₗ[P] P ⊗[ℂ] E :=
    { toFun := j
      map_add' := j.map_add
      map_smul' := hP }
  let b := Module.Free.chooseBasis ℂ P
  intro W _ _ _ τ
  obtain ⟨U,hU,hc⟩ := ht τ
  obtain ⟨S,hS,hs⟩ := tensor_bound (P := P) U
  refine ⟨S.comap e,finite_preimage e hj S hS,?_⟩
  intro f hf w
  change j (f w) ∈ S
  apply tensor_expand b
  intro i
  let l : W →ₗ[ℂ] E := (Finsupp.lapply i).comp
    ((equivFinsuppOfBasisLeft b).toLinearMap.comp (j.comp f))
  apply hs
  refine hc l ?_ w
  intro g y
  change equivFinsuppOfBasisLeft b (j (f (τ g y))) i =
    u g (equivFinsuppOfBasisLeft b (j (f y)) i)
  rw [hf,he,tensor_move]

omit [IsNoetherianRing P] [Algebra ℂ P] in
theorem enlarge_scalars {X B : Type} [Ring B] [AddCommGroup X] [Module P X] [Module B X]
    (hp : ∀ r : P, ∃ b : B, ∀ x : X, r • x = b • x)
    (S : Submodule P X) (hs : S.FG) :
    ∃ U : Submodule B X, U.FG ∧ ∀ x ∈ S, x ∈ U := by
  obtain ⟨T,rfl⟩ := hs
  refine ⟨Submodule.span B (T : Set X),⟨T,rfl⟩,?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r y _ hy =>
    obtain ⟨b,he⟩ := hp r
    rw [he]
    exact Submodule.smul_mem _ b hy

end BMSZ.AC.Rees
