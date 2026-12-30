import CombUnipotent.LeviExtension.TruncatedCompact
import CombUnipotent.LeviExtension.FibreTranslatesImage
import CombUnipotent.LeviExtension.WeakDerivativeMem
import CombUnipotent.LeviExtension.SimultaneousDual
import CombUnipotent.LeviExtension.SimultaneousDerivative

/-! # The compact differential on all components at once -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.LocalEvaluation
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module Columns CompactLift

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
  [Module Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y)

  {F : ℕ → End ℂ Y}

/-- Differentiate along one compact curve on the entire tuple of
coefficients. The resulting linear combination of translates is shared
by every entry of the tuple, including at reducibility points. -/
theorem simultaneous_compact
    (hk : ∀ k n x, F n (E.ρ k x) = E.ρ k (F n x))
    (c : Q.k) (n : ℕ) (y : Y) :
    ∃ w ∈ translates E.ρ y, ∀ i : Fin n, E.e (F i w) =
      M.D ⟨c.val,(Q.mem_k.mp c.prop).1⟩ (E.e (F i y)) := by
  obtain ⟨γ,_,_,_,hγ⟩ := M.diff c
  let a : Q.g := ⟨c.val,(Q.mem_k.mp c.prop).1⟩
  let U : Y →ₗ[ℂ] (Fin n → X) := LinearMap.pi fun i ↦ E.e.comp (F i)
  let v : Fin n → X := fun i ↦ M.D a (E.e (F i y))
  let A : ℂ → Fin n → X := fun z i ↦ M.K (γ z) (E.e (F i y))
  have hA (z : ℂ) : A z ∈ Submodule.span ℂ (Set.range fun k ↦ U (E.ρ k y)) := by
    apply Submodule.subset_span
    refine ⟨γ z,?_⟩
    funext i
    change E.e (F i (E.ρ (γ z) y)) = M.K (γ z) (E.e (F i y))
    rw [hk,E.compact]
  have hv := weak_derivative_mem _ A v hA (fun f ↦
    simultaneous_derivative f A v (simultaneous_dual f) (fun i g ↦ hγ (E.e (F i y)) g))
  obtain ⟨w,hw,h⟩ := fibre_translates_image E.ρ U y hv
  exact ⟨w,hw,fun i ↦ congrFun h i⟩

/-- For each compact direction the division is linear on the entire
two-parameter module and preserves every cyclic compact subspace. -/
theorem line_compact
    (h : ∀ x y : Y, (∀ n, E.e (F n x) = E.e (F n y)) → x = y)
    (hk : ∀ k n x, F n (E.ρ k x) = E.ρ k (F n x))
    (hproj : ∀ m n y, F m (F n y) = if m = n then F n y else 0)
    (hs : ∀ y, ∃ n, ∑ i ∈ Finset.range n, F i y = y)
    (ht : Raises F (fun y ↦ t • y)) (hd : ∀ a, Raises F (E.D a))
    (hi : Function.Injective (fun y : Y ↦ t • y)) (c : Q.k) :
    ∃ d : End Plane Y, (∀ y, d y ∈ translates E.ρ y) ∧
      ∀ y, E.D ⟨c.val,(Q.mem_k.mp c.prop).1⟩ y = t • d y := by
  refine E.linear_compact_quotient hi _ fun y ↦ ?_
  obtain ⟨n,hn⟩ := hs y
  obtain ⟨w,hw,he⟩ := E.simultaneous_compact hk c n y
  exact ⟨w,hw,E.compact_translate_divides h hk hproj ht hd hn hw _ he⟩

end BMSZ.Theory.LeviExtension.LocalEvaluation
