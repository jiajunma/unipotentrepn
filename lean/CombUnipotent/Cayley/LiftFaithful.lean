import CombUnipotent.Cayley.LiftLevi

/-! # Ordinary matrix unipotence in the faithful action on the classical space plus the character line -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}
namespace Lift
variable {a b : V ≃ₗ[ℂ] V} {i j : G}

def representation (p : Cover G C) (η : G →* ℂ) : G →* Module.End ℂ (V × ℂ) where
  toFun i := (p.rep i).toLinearMap.prodMap (Algebra.lmul ℂ ℂ (η i))
  map_one' := by rw [map_one,map_one,map_one]; rfl
  map_mul' i j := by rw [map_mul,map_mul,map_mul,LinearMap.prodMap_mul];rfl

omit [FiniteDimensional ℂ V] in
theorem evaluating (i : G) (x : V × ℂ) : representation p η i x = (p.rep i x.1,η i * x.2) :=
  rfl

omit [FiniteDimensional ℂ V] in
theorem faithful (H : Standard p η) : Function.Injective (representation p η) := by
  intro i j h
  apply H.ext
  · exact LinearEquiv.ext (fun v ↦ congrArg Prod.fst (LinearMap.congr_fun h (v,0)))
  have hh := congrArg Prod.snd (LinearMap.congr_fun h (0,1))
  simpa only [evaluating,mul_one] using hh

omit [FiniteDimensional ℂ V] in
theorem power (i : G) (x : V × ℂ) (n : ℕ) :
    ((representation p η i-1)^n) x =
    ((((p.rep i).toLinearMap - 1)^n) x.1,(η i-1)^n * x.2) := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [pow_succ',pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h]
    apply Prod.ext
    · rfl
    simp only [LinearMap.sub_apply,evaluating,one_apply_eq_self,Prod.snd_sub]
    ring

omit [FiniteDimensional ℂ V] in
theorem unipotent_iff (i : G) :
    IsNilpotent (representation p η i - 1) ↔
      IsNilpotent ((p.rep i).toLinearMap - 1) ∧ η i = 1 := by
  constructor
  · rintro ⟨n,h⟩
    constructor
    · refine ⟨n,LinearMap.ext fun v ↦ ?_⟩
      have hh := congrArg Prod.fst (LinearMap.congr_fun h (v,0))
      rw [power] at hh
      exact hh
    · have hη := congrArg Prod.snd (LinearMap.congr_fun h (0,1))
      rw [power] at hη
      change (η i-1)^n * 1 = 0 at hη
      exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨n,by simpa only [mul_one] using hη⟩)
  rintro ⟨⟨n,hn⟩,he⟩
  refine ⟨n+1,LinearMap.ext fun x ↦ ?_⟩
  rw [power,he,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,pow_succ,hn,zero_mul]
  rfl

theorem unipotent_radical (H : Standard p η) (t : Normal C) :
    IsGreatest {U : Subgroup (point p t) |
      U.Normal ∧ ∀ x ∈ U, IsNilpotent (representation p η x.val - 1)} (radical H t) := by
  simp only [unipotent_iff]
  exact greatest H t

end Lift

end Levi

end BMSZ.Cayley
