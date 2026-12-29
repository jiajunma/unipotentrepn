import CombUnipotent.Analysis.IntegralCycleReflectionStabilizer
import CombUnipotent.Homogeneous.ClassMap

/-! # A positive map specified on all generators of a bundle group -/

noncomputable section
namespace BMSZ.AC.Joint
open Cayley.KS Finsupp
open scoped Classical Fibres

variable {α β : Type*} {B : Fibres α} {C : Fibres β}

theorem monotone (f : B.K →+ C.K) (hp : ∀ i, 0 ≤ f (B.bundle i)) : Monotone f := by
  have h (x) (hx : x ∈ B.effective) : f x ∈ C.effective := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i,_,rfl⟩ := hx
      exact C.nonneg.mp (hp i)
    | zero => rw [map_zero]; exact C.effective.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact C.effective.add_mem hx hy
  intro x y he
  change f y - f x ∈ C.effective
  rw [← map_sub]
  exact h _ he

/-- The value may be a sum on different target orbits. A positive-rank
generator may also map to zero. -/
theorem positive (v : B.ι → C.K) (hp : ∀ i, 0 ≤ v i)
    (ha : ∀ i j k, B.sequence i j k → v j = v i + v k) :
    ∃ f : B.K →+ C.K, Monotone f ∧ ∀ i, f (B.bundle i) = v i := by
  let w := linearCombination ℤ v
  have h : B.relations ≤ LinearMap.ker w := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,k,e,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_add]
    simp only [w,linearCombination_single,one_smul,ha i j k e,sub_self]
  let f := (B.relations.liftQ w h).toAddMonoidHom
  have he (i) : f (B.bundle i) = v i := by
    change (linearCombination ℤ v) (single i 1) = _
    rw [linearCombination_single,one_smul]
  exact ⟨f,monotone f (fun i ↦ (he i).symm ▸ hp i),he⟩

end BMSZ.AC.Joint
