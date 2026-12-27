import CombUnipotent.Cayley.ComplexModel

/-! # The dimension of Hom from each string for arbitrary complex triples -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace JM
open Analysis
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {ρ π : Sl →ₗ⁅ℂ⁆ Module.End ℂ V} {xs : DualPart}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}
  {σ : Sl →ₗ⁅ℂ⁆ Module.End ℂ W} {f : V ≃ₗ[ℂ] W}
variable {n : ℕ}

def multiplicity (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) (n : ℕ) :
    Submodule ℂ (St.Std n →ₗ[ℂ] V) where
  carrier := {u | ∀ a x, ρ a (u x) = u ((St.triple n).hom a x)}
  zero_mem' := by intro a x; simp
  add_mem' := by
    intro u v hu hv a x
    rw [LinearMap.add_apply,map_add,hu a,hv a,LinearMap.add_apply]
  smul_mem' := by
    intro c u hu a x
    rw [LinearMap.smul_apply,map_smul,hu a,LinearMap.smul_apply]

abbrev Mult (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) (n : ℕ) := ↥(multiplicity ρ n)

theorem compatible (t : Normal C) (n : ℕ) :
    multiplicity t.hom n = St.multiplicity t n := rfl

def post (h : Respects ρ σ f) (u : Mult ρ n) : Mult σ n :=
  ⟨f.toLinearMap.comp u.val,fun a x ↦
    (h a (u.val x)).trans (congrArg f (u.prop a x))⟩

def Respects.push (h : Respects ρ σ f) (n : ℕ) : Mult ρ n ≃ₗ[ℂ] Mult σ n where
  toFun := post h
  invFun := post h.symm
  left_inv u := Subtype.ext (LinearMap.ext fun x ↦ f.symm_apply_apply (u.val x))
  right_inv u := Subtype.ext (LinearMap.ext fun x ↦ f.apply_symm_apply (u.val x))
  map_add' u v := Subtype.ext (LinearMap.ext fun x ↦ map_add f (u.val x) (v.val x))
  map_smul' c u := Subtype.ext (LinearMap.ext fun x ↦ map_smul f c (u.val x))

variable [FiniteDimensional ℂ V]

theorem dimension (h : Skew C ρ) (n : ℕ) :
    finrank ℂ (Mult ρ n) + column (ρ Sl.E) (n+1) = column (ρ Sl.E) n := by
  obtain ⟨P,hP⟩ := model h
  obtain ⟨l,hl⟩ := P.t.raising
  have hc := nilpotent_columns hl
  have hk : HasColumns (ρ Sl.E) (jordanColumns P.t.E l) :=
    (Jordan.similar_iff hc).mp ⟨P.g,by simpa only [St.map_E] using! hP Sl.E⟩
  rw [← (hP.push n).finrank_eq,← hk.height,← hk.height,hc.height,hc.height]
  exact St.row_dimension P.hs P.t n

theorem row_length (h : Skew C ρ) (hc : HasColumns (ρ Sl.X) xs) (n : ℕ) :
    finrank ℂ (Mult ρ n) + xs.getD (n+1) 0 = xs.getD n 0 := by
  rw [(columns_X.mp hc).height,(columns_X.mp hc).height]
  exact dimension h n

theorem finite_support (h : Skew C ρ) :
    ∃ k, ∀ n ≥ k, finrank ℂ (Mult ρ n) = 0 := by
  obtain ⟨k,hk⟩ := raising ρ
  refine ⟨k,fun n hn ↦ ?_⟩
  have he := dimension h n
  have hz : column (ρ Sl.E) n = 0 := by
    rw [column,pow_eq_zero_of_le hn hk,range_zero,inf_bot_eq,finrank_bot]
  omega

end JM

end BMSZ.Cayley
