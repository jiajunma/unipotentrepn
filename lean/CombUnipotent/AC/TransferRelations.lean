import CombUnipotent.AC.TransferStability
import CombUnipotent.AC.TransferDiagonal

/-! # The transferred ideal annihilates all further equivariant quotients -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
  {W : Type} [Ring W] [Algebra ℂ W]
  (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] W)
  {P M T : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup T] [Module ℂ T] (a : W →ₐ[ℂ] End ℂ P)
  (d : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] End ℂ M)
  (q : P →ₗ[ℂ] M →ₗ[ℂ] T)

variable (J : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ L))
  (hJ : ∀ u ∈ J, ∀ m, d u m = 0) (h : Diagonal ρ a d q)

include h hJ in
/-- The right factor in a relation acts on the representative in P.
No action of W on the quotient T is assumed. -/
theorem incoming_zero {w : W} (hw : w ∈ incoming ρ J) (p : P) (m : M) :
    q (a w p) m = 0 := by
  refine right_zero a (q.flip m) _ ?_ hw p
  rintro _ ⟨u,hu,rfl⟩ y
  change q (a (ρ (antipode L u)) y) m = 0
  rw [move_word ρ a d q h,hJ u hu,map_zero]

variable {U : Type} [Ring U] [Algebra ℂ U] (μ : U →ₐ[ℂ] W)
  (hc : ∀ u v, Commute (μ u) (ρ v)) (b : U →ₐ[ℂ] End ℂ T)
  (hq : Submodule.span ℂ (Set.range (fun z : P × M ↦ q z.1 z.2)) = ⊤)
  (hb : ∀ u p m, b u (q p m) = q (a (μ u) p) m)

include h hJ hq hb in
/-- The two-sided inverse image kills the whole quotient. -/
theorem right_relations (u : U) (hu : u ∈ transfer ρ J μ hc) : b u = 0 := by
  have hzero : Submodule.span ℂ (Set.range (fun z : P × M ↦ q z.1 z.2)) ≤
      LinearMap.ker (b u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,m⟩,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,hb]
    exact incoming_zero ρ a d q J hJ h ((mem_transfer ρ J μ hc u).mp hu) p m
  rw [hq] at hzero
  exact LinearMap.ker_eq_top.mp (top_unique hzero)

include h hJ hq hb in
theorem quotient_relations {N : Type} [AddCommGroup N] [Module ℂ N]
    (c : U →ₐ[ℂ] End ℂ N) (f : T →ₗ[ℂ] N) (hf : Function.Surjective f)
    (e : ∀ u x, f (b u x) = c u (f x))
    (u : U) (hu : u ∈ transfer ρ J μ hc) : c u = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hf y
  rw [← e,right_relations ρ a d q J hJ h μ hc b hq hb u hu,LinearMap.zero_apply,
    map_zero,LinearMap.zero_apply]

end BMSZ.AC.IdealTransfer
