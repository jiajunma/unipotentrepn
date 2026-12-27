import CombUnipotent.Analysis.IntegralLeviFactors
import CombUnipotent.Analysis.IntegralMarkCharacterCompact
import CombUnipotent.Analysis.IntegralMarkStarKernel

/-! # Determinants and induction on fixed spaces -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}

namespace Levi
open BMSZ.Analysis.SectionTen.Moment
variable {B : Subgroup (V ≃ₗ[ℂ] V)}
  {χ θ : C.complexK →* ℂ} {p q : C.complexK}

omit [FiniteDimensional ℂ V] in
theorem grade_stable (p : C.complexK) (a : ℂ) : Stable p.val (C.S.eigenspace a) := by
  intro x hx
  rw [Module.End.mem_eigenspace_iff,(C.mem_complexK.mp p.prop).2,
    Module.End.mem_eigenspace_iff.mp hx,map_smul]

def powerDet (C : ClassicalSpace V) (a : ℂ) (j : ℤ) : C.complexK →* ℂ where
  toFun p := gradeDet C p.val a ^ j
  map_one' := by
    rw [gradeDet,detOn_id (fun _ _ ↦ rfl),one_zpow]
  map_mul' p q := by
    change detOn (p.val * q.val) (C.S.eigenspace a)^j = _
    rw [Characters.detOn_mul (grade_stable p a) (grade_stable q a),mul_zpow]
    rfl

theorem det_square (h : ∀ x ∈ U, g (g x - x) = g x - x) (hu : Stable g U) :
    detOn g U = 1 := by
  let F := U ⊓ linearFixed g.toLinearMap
  have he (x : V) (hx : x ∈ F) : g x = x := mem_linearFixed.mp hx.2
  have hf : Stable g F := fun x hx ↦ (he x hx).symm ▸ hx
  let P := F.comap U.subtype
  have hz := detOn_exact hu hf inf_le_left P.mkQ P.mkQ_surjective
    (fun v ↦ Submodule.Quotient.mk_eq_zero _) LinearMap.id (fun v ↦ by
      apply (Submodule.Quotient.eq _).mpr
      exact ⟨U.sub_mem (hu v v.prop) v.prop,mem_linearFixed.mpr (h v v.prop)⟩)
  rw [hz,det_id,detOn_id he,mul_one]

theorem det_rank_one (h : Stable g U) {v : V} (hv : v ∈ U)
    (φ : Module.Dual ℂ V) (he : ∀ x ∈ U, g x = x + φ x • v) :
    detOn g U = 1 + φ v := by
  by_cases hz : ∀ x ∈ U, φ x = 0
  · rw [hz v hv,add_zero]
    exact detOn_id (fun x hx ↦ by rw [he x hx,hz x hx,zero_smul,add_zero])
  push Not at hz
  obtain ⟨a,ha,hn⟩ := hz
  let F := U ⊓ ker φ
  have hi (x : V) (hx : x ∈ F) : g x = x := by
    rw [he _ hx.1,mem_ker.mp hx.2,zero_smul,add_zero]
  have hf : Stable g F := fun x hx ↦ (hi x hx).symm ▸ hx
  let π := φ ∘ₗ U.subtype
  have hp : Function.Surjective π := by
    intro t
    refine ⟨(t / φ a) • (⟨a,ha⟩ : U),?_⟩
    rw [map_smul,smul_eq_mul]
    exact div_mul_cancel₀ _ hn
  have h₁ : ∀ y : U, π y = 0 ↔ y.val ∈ F :=
    fun y ↦ ⟨fun h ↦ ⟨y.prop,mem_ker.mpr h⟩,fun h ↦ mem_ker.mp h.2⟩
  rw [detOn_exact h hf inf_le_left π hp h₁ ((1+φ v) • LinearMap.id),
    detOn_id hi,det_smul,finrank_self,pow_one,det_id,mul_one,one_mul]
  intro y
  change φ (g y) = (1+φ v) * φ y
  rw [he y y.prop,map_add,map_smul,smul_eq_mul]
  ring

def fixed (p : C.complexK) := linearFixed p.val.toLinearMap

omit [FiniteDimensional ℂ V] in
theorem mem_fixed {v : V} : v ∈ fixed p ↔ p.val v = v := mem_linearFixed

theorem increase (F : C.complexK → Submodule ℂ V)
    (h : ∀ g, χ g = θ g ∨ ∃ z, χ z = θ z ∧ F g < F (z*g)) : χ = θ := by
  suffices aux : ∀ n : ℕ, ∀ g, finrank ℂ V ≤ finrank ℂ (F g) + n → χ g = θ g by
    exact MonoidHom.ext fun g ↦ aux _ g (Nat.le_add_left _ _)
  intro n
  induction n with
  | zero =>
    intro g hg
    rcases h g with h|⟨z,_,hz⟩
    · exact h
    have := Submodule.finrank_lt_finrank_of_lt hz
    have := Submodule.finrank_le (F (z*g))
    omega
  | succ n ih =>
    intro g hg
    rcases h g with h|⟨z,he,hz⟩
    · exact h
    have hu := ih (z*g) (by have := Submodule.finrank_lt_finrank_of_lt hz;omega)
    rw [map_mul,map_mul,he] at hu
    exact mul_left_cancel₀ (char_nonzero θ z) hu

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
