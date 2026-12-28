import CombUnipotent.Cayley.Fibres

/-! # Ranks on a family of orbitwise bundle presentations -/

noncomputable section

namespace BMSZ.Cayley.KS.Fibres
open Module Finsupp
open scoped Classical

variable {ι : Type} {α : Type*} (B : ι → Fibres α)

/-- A family of presentations on a common orbit space. Generators
remember their parameter and every exact sequence stays on its fibre. -/
def family : Fibres α where
  ι := Σ i, (B i).ι
  base x := (B x.1).base x.2
  fibre x := (B x.1).fibre x.2
  add x := inferInstance
  module x := inferInstance
  finite x := inferInstance
  sequence x y z := ∃ (i : ι) (a b c : (B i).ι), (B i).sequence a b c ∧
    x = ⟨i,a⟩ ∧ y = ⟨i,b⟩ ∧ z = ⟨i,c⟩
  same := by
    rintro _ _ _ ⟨i,a,b,c,h,rfl,rfl,rfl⟩
    exact (B i).same h
  exact := by
    rintro _ _ _ ⟨i,a,b,c,h,rfl,rfl,rfl⟩
    exact (B i).exact h

variable (i : ι)

def insertGenerator : ((B i).ι →₀ ℤ) →ₗ[ℤ] (family B).K :=
  linearCombination ℤ (fun a ↦ (family B).bundle ⟨i,a⟩)

theorem insert_single (a : (B i).ι) :
    insertGenerator B i (single a 1) = (family B).bundle ⟨i,a⟩ := by
  rw [insertGenerator,linearCombination_single,one_smul]

theorem insert_relations : (B i).relations ≤ LinearMap.ker (insertGenerator B i) := by
  apply Submodule.span_le.mpr
  rintro x ⟨a,b,c,h,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_add,insert_single,insert_single,insert_single]
  exact sub_eq_zero.mpr ((family B).bundle_add ⟨i,a,b,c,h,rfl,rfl,rfl⟩)

def includeClass : (B i).K →ₗ[ℤ] (family B).K :=
  (B i).relations.liftQ (insertGenerator B i) (insert_relations B i)

theorem weak_includeClass (x : (B i).K) :
    (family B).weak (includeClass B i x) = (B i).weak x := by
  have h : (family B).weak.comp (insertGenerator B i) = (B i).onGenerators := by
    ext a j
    change (family B).weak (insertGenerator B i (single a 1)) j = (B i).onGenerators (single a 1) j
    rw [insert_single]
    exact DFunLike.congr_fun (((family B).weak_bundle ⟨i,a⟩).trans ((B i).on_single a).symm) j
  induction x using Submodule.Quotient.induction_on with
  | _ x => exact DFunLike.congr_fun h x

end BMSZ.Cayley.KS.Fibres
