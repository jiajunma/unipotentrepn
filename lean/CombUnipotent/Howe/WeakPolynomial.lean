import CombUnipotent.Howe.AlgebraicCompact
import CombUnipotent.Howe.SlotMotion
import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin

/-!
# Polynomial actions with the topology of the algebraic dual

Use the weak topology only to compare with the compact intertwiner
calculus. Every algebraic linear map is continuous in this topology.
The subspace statements below concern the original polynomial module.
-/

noncomputable section
namespace BMSZ.AC.Orbits

open Module Analysis.SectionTen.Moment.Fock Howe MvPolynomial

variable {ι K E : Type} [Group K] [AddCommGroup E] [Module ℂ E]

def testTopology (ι : Type) : TopologicalSpace (Pol ι) :=
  inferInstanceAs (TopologicalSpace (WeakBilin (Dual.eval ℂ (Pol ι))))

attribute [local instance] testTopology

theorem testAdd (ι : Type) : IsTopologicalAddGroup (Pol ι) :=
  inferInstanceAs (IsTopologicalAddGroup (WeakBilin (Dual.eval ℂ (Pol ι))))

attribute [local instance] testAdd

theorem test_continuous (T : End ℂ (Pol ι)) : Continuous T := by
  have : (Dual.eval ℂ (Pol ι)).IsWeak := ⟨rfl⟩
  apply LinearMap.IsWeak.continuous_of_continuous_eval (Dual.eval ℂ (Pol ι))
  exact fun l ↦ LinearMap.IsWeak.continuous_eval (Dual.eval ℂ (Pol ι)) (l.comp T)

def weakAction (π : K →* End ℂ (Pol ι)) : K →* (Pol ι →L[ℂ] Pol ι) where
  toFun k := ⟨π k,test_continuous _⟩
  map_one' := ContinuousLinearMap.ext fun p ↦ DFunLike.congr_fun (map_one π) p
  map_mul' k l := ContinuousLinearMap.ext fun p ↦ DFunLike.congr_fun (map_mul π k l) p

variable [TopologicalSpace K] [IsTopologicalGroup K] [Fintype ι]

theorem compact_motion {π : K →* End ℂ (Pol ι)} (hπ : LocallyFinite π)
    {β : (ι → ℂ) →ₗ[ℂ] E} {G : Set (End ℂ E)} (χ : K →* ℂ) (hc : Continuous χ)
    (κ : K → End ℂ E) (hk : Set.range κ = G)
    (h : ∀ k, ∃ q : End ℂ (ι → ℂ), (∀ z, β (q z) = κ k (β z)) ∧
      ∀ z p, eval z (π k p) = χ k * eval (q z) p) :
    Nonempty (CompactMotion β LinearMap.id G (weakAction π)) := by
  choose q hq he using h
  let r := fun k ↦ χ k⁻¹ • π k
  have hf : LocallyFinite r := hπ.weight (hc.comp continuous_inv)
  have hsub (k z p) : eval z (r k p) = eval (q k z) p := by
    change eval z (χ k⁻¹ • π k p) = _
    rw [← C_mul',map_mul,eval_C,he,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  have hr (k l p) : r (k*l) p = r k (r l p) := by
    change χ (k*l)⁻¹ • π (k*l) p = χ k⁻¹ • π k (χ l⁻¹ • π l p)
    rw [mul_inv_rev,map_mul,map_mul,map_smul,smul_smul,mul_comm (χ l⁻¹)]
    rfl
  let R : PolynomialMotion K ι := {
    op := r
    mul := hr
    finite := hf
    product k p t := by
      apply MvPolynomial.funext
      intro z
      rw [hsub,map_mul,map_mul,hsub,hsub]
    degree k := degree_of_pull (c := 1) (q := q k) fun z p ↦ by rw [hsub,one_mul] }
  refine ⟨χ,κ,hk,R,?_,q,hsub,hq⟩
  intro k p
  change π k p = χ k • χ k⁻¹ • π k p
  rw [smul_smul,← map_mul,mul_inv_cancel,map_one,one_smul]

end BMSZ.AC.Orbits
