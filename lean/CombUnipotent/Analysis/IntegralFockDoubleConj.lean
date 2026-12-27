import CombUnipotent.Analysis.IntegralFockDoubleFinite

/-! # Conjugation and agreement tests for lifts to a standard covering group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.CoverData
open Heisenberg Heisenberg.Canonical.Action RootDensity Symplectic Symplectic.Two
  Positive.ClassicalRoots

variable {A U : ClassicalGroup} (a : A.CoverData) (u : U.CoverData)
  (f : A.G →* U.H) (hf : Continuous f)
  (ψ : A.native.K →* U.G) (hψ : Continuous ψ)
  (hp : ∀ k : A.native.K, U.native.cover.proj (ψ k) = f k.val)

include a u in
theorem agree {g h : A.G → U.G} (hg : Continuous g) (hh : Continuous h)
    (he : ∀ x, U.native.cover.proj (g x) = U.native.cover.proj (h x))
    (hk : ∀ x : A.native.K, g x.val = h x.val) (x : A.G) : g x = h x := by
  obtain ⟨p,hc,rfl,h₀⟩ := A.native.to_compact a.finite x
  let d (t : ℝ) := g (p t) * (h (p t))⁻¹
  have : Finite U.native.cover.proj.ker := u.finite.to_subtype
  have hm (t) : d t ∈ U.native.cover.proj.ker := by
    rw [MonoidHom.mem_ker]
    simp only [d,map_mul,map_inv,he,mul_inv_cancel]
  have e : (⟨d 1,hm 1⟩ : U.native.cover.proj.ker) = ⟨d 0,hm 0⟩ :=
    (isPreconnected_range (((hg.comp hc).mul (hh.comp hc).inv).subtype_mk hm)).subsingleton
      (Set.mem_range_self 1) (Set.mem_range_self 0)
  apply mul_inv_eq_one.mp
  exact (show d 1 = d 0 from congrArg Subtype.val e).trans
    (mul_inv_eq_one.mpr (hk ⟨p 0,h₀⟩))

def adjoint (U : ClassicalGroup) (x : U.H) (y : U.G) : U.G :=
  let b := Function.surjInv U.native.cover.onto x
  b * y * b⁻¹

theorem adjoint_proj (x : A.G) (y : U.G) :
    U.native.cover.proj (adjoint U (f x) y) = f x * U.native.cover.proj y * (f x)⁻¹ := by
  simp only [adjoint,map_mul,map_inv,Function.surjInv_eq]

include u in
theorem adjoint_of_lift (b y : U.G) :
    adjoint U (U.native.cover.proj b) y = b * y * b⁻¹ := by
  let v := Function.surjInv U.native.cover.onto (U.native.cover.proj b)
  have h : U.native.cover.proj (b⁻¹ * v) = 1 := by
    rw [map_mul,map_inv,show U.native.cover.proj v = _ from Function.surjInv_eq _ _,inv_mul_cancel]
  have he := mul_inv_eq_iff_eq_mul.mp (u.central h y)
  change v * y * v⁻¹ = _
  apply mul_right_cancel (b := v)
  rw [inv_mul_cancel_right,mul_assoc _ b⁻¹,mul_assoc b y,he,← mul_assoc,mul_inv_cancel_left]

include u in
theorem adjoint_cont (y : U.G) : Continuous (fun b ↦ adjoint U b y) := by
  let h := U.native.cover
  refine (h.openMap.isQuotientMap h.cont h.onto).continuous_iff.mpr ?_
  simp only [Function.comp_def,h,u.adjoint_of_lift]
  fun_prop

include u hp in
theorem adjoint_move (g : A.G) (v : A.native.K) (y : U.G) :
    adjoint U (f (g*v.val)) y = adjoint U (f g) (ψ v * y * (ψ v)⁻¹) := by
  obtain ⟨b,hb⟩ := U.native.cover.onto (f g)
  rw [map_mul,← hb,← hp,← map_mul,u.adjoint_of_lift,u.adjoint_of_lift,mul_inv_rev]
  simp only [mul_assoc]

include a u hf hp in
theorem adjoint_kernel (g : A.G) (k : A.native.K) (hk : A.native.cover.proj k.val = 1) :
    adjoint U (f g) (ψ k) = ψ k := by
  refine a.agree u ((u.adjoint_cont (ψ k)).comp hf) continuous_const ?_ ?_ g
  · intro x
    rw [Function.comp_apply,adjoint_proj,hp,← map_inv,← map_mul,← map_mul,a.central hk]
  intro x
  rw [Function.comp_apply,← hp,u.adjoint_of_lift,← map_inv,← map_mul,← map_mul]
  exact congrArg ψ (Subtype.ext (a.central hk x.val))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.CoverData
