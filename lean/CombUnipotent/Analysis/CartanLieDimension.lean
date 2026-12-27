import CombUnipotent.Analysis.CartanLiePositive
import CombUnipotent.Classical.Trace

/-! # The noncompact summand and its real dimension -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

open Module

theorem sigma_add (C : ClassicalSpace V) (A B : Module.End ℂ V) :
    C.sigma (A+B) = C.sigma A + C.sigma B := by
  ext x
  obtain ⟨y,rfl⟩ := C.J_surjective x
  simp only [C.sigma_J,LinearMap.add_apply,map_add]

theorem sigma_sub (C : ClassicalSpace V) (A B : Module.End ℂ V) :
    C.sigma (A-B) = C.sigma A - C.sigma B := by
  ext x
  obtain ⟨y,rfl⟩ := C.J_surjective x
  simp only [C.sigma_J,LinearMap.sub_apply,map_sub]

theorem sigma_zero (C : ClassicalSpace V) : C.sigma 0 = 0 := by
  ext x
  obtain ⟨y,rfl⟩ := C.J_surjective x
  simp [C.sigma_J]

def complexify (C : ClassicalSpace V) :
    noncompact C × noncompact C →ₗ[ℝ] C.p where
  toFun x := ⟨x.1.val + Complex.I • x.2.val,C.p.add_mem
    ((C.mem_p).mpr ⟨x.1.property.1.1,x.1.property.2⟩)
    (C.p.smul_mem _ ((C.mem_p).mpr ⟨x.2.property.1.1,x.2.property.2⟩))⟩
  map_add' x y := by
    apply Subtype.ext
    simp [smul_add,add_add_add_comm]
  map_smul' a x := by
    apply Subtype.ext
    simp [smul_add,smul_comm Complex.I a]

theorem complexify_inj (C : ClassicalSpace V) : Function.Injective (complexify C) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  have he : x.val + Complex.I • y.val = 0 := congrArg Subtype.val h
  have he' := congrArg C.sigma he
  rw [sigma_add,C.sigma_smul,(C.sigma_eq_iff _).mpr x.property.1.2,
    (C.sigma_eq_iff _).mpr y.property.1.2,Complex.conj_I,neg_smul,sigma_zero] at he'
  have hx : x.val = 0 := by
    have e := congrArg₂ (· + ·) he he'
    rw [add_add_add_comm,add_neg_cancel,add_zero,add_zero,← two_smul ℂ] at e
    exact (smul_eq_zero.mp e).resolve_left two_ne_zero
  rw [hx,zero_add] at he
  exact Prod.ext (Subtype.ext hx) (Subtype.ext ((smul_eq_zero.mp he).resolve_left Complex.I_ne_zero))

theorem noncompact_dim [FiniteDimensional ℂ V] (C : ClassicalSpace V) :
    finrank ℝ (noncompact C) ≤ finrank ℂ C.p := by
  have h := LinearMap.finrank_le_finrank_of_injective (complexify_inj C)
  rw [finrank_prod,← finrank_mul_finrank ℝ ℂ C.p,Complex.finrank_real_complex] at h
  omega

def Small (C : ClassicalSpace V) (R : Signature) : Prop :=
  finrank ℂ C.p ≤ Fintype.card R.Positive + R.rank

namespace Positive
variable (P : Positive H)

def pMap : Pos R × Coord R.rank →ₗ[ℝ] noncompact C where
  toFun p := ⟨P.minus p.1 + gen H p.2,
    (noncompact C).add_mem (P.minus_mem _) ⟨gen_real H _,gen_theta H _⟩⟩
  map_add' x y := by
    apply Subtype.ext
    simp [add_add_add_comm]
  map_smul' a x := by
    apply Subtype.ext
    simp [smul_add]

theorem pInj : Function.Injective P.pMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  obtain ⟨hx,hy⟩ := P.independent x.1 x.2 (congrArg Subtype.val h)
  exact Prod.ext hx hy

theorem split [FiniteDimensional ℂ V] (hs : Small C R) (h : A ∈ noncompact C) :
    ∃ x v, P.minus x + gen H v = A := by
  have he : finrank ℝ (Pos R × Coord R.rank) = finrank ℝ (noncompact C) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective P.pInj) ?_
    rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin]
    exact (noncompact_dim C).trans hs
  obtain ⟨⟨x,v⟩,he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
    P.pInj ⟨A,h⟩
  exact ⟨x,v,congrArg Subtype.val he⟩

end Positive
end BMSZ.Analysis.Polar.Lie
