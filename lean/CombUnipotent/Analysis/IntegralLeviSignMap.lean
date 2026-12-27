import CombUnipotent.Analysis.IntegralLeviReflection

/-! # Comparison with the two determinant signs in arbitrary groups -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}

open Graded.Levi
variable {l : ℕ} {D : StringFamily C l} (H : Frame D)
  {U : Type*} [Group U] {χ : C.complexK →* U}
  {v w z y : V} {g : V ≃ₗ[ℂ] V} {p q : C.complexK}

namespace CayleyTrivial
variable (hd : C.d = 1) (hε : C.ε = 1)

theorem agree {θ : C.complexK →* U} (F : C.complexK → Submodule ℂ V)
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
    exact mul_left_cancel hu


include hd hε in
theorem choose_reflection (h : CayleyTrivial χ) (a : ℂ) :
    ∃ u : U, u*u = 1 ∧ (∃ p, χ p = u) ∧ (∀ p, Commute u (χ p)) ∧
      ∀ (v : V) (hg : C.S v = a • v) (hv : C.B v v ≠ 0), χ (reflect hd hε hg hv) = u := by
  by_cases he : ∃ v : V, C.S v = a • v ∧ C.B v v ≠ 0
  · obtain ⟨v,hg,hv⟩ := he
    let r := reflect hd hε hg hv
    refine ⟨χ r,by rw [← map_mul,show r*r=1 from reflect_square hd hg hε hv,map_one],
      ⟨r,rfl⟩,?_,fun _ hg' hv' ↦ reflection_grade hd hε hg' hv' h hg hv⟩
    intro p
    have hg' : C.S (p.val v) = a • p.val v := by rw [grade,hg,map_smul]
    have hv' : C.B (p.val v) (p.val v) ≠ 0 := by rw [Graded.Levi.isometry];exact hv
    let u := reflect hd hε hg' hv'
    have hr : p*r = u*p := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      change p.val (r.val x) = u.val (p.val x)
      rw [reflect_apply,reflect_apply,map_add,map_smul,Graded.Levi.isometry,Graded.Levi.isometry]
    have hh : χ u = χ r := reflection_grade hd hε hg' hv' h hg hv
    change χ r * χ p = χ p * χ r
    rw [← map_mul χ p,hr,map_mul,hh]
  exact ⟨1,one_mul _,⟨1,map_one _⟩,fun _ ↦ Commute.one_left _,fun v hg hv ↦
    (he ⟨v,hg,hv⟩).elim⟩

def sign_map (hd : C.d = 1) (ha : a = 1 ∨ a = -1) (u : U) (hu : u*u = 1) :
    C.complexK →* U where
  toFun p := if gradeDet C p.val a = -1 then u else 1
  map_one' := by rw [gradeDet,detOn_id (fun _ _ ↦ rfl)];norm_num
  map_mul' p q := by
    have he : gradeDet C (p*q).val a = gradeDet C p.val a * gradeDet C q.val a :=
      Characters.detOn_mul (grade_stable p a) (grade_stable q a)
    rw [he]
    rcases sq_eq_one_iff.mp (sign_square hd p ha) with hp|hp <;>
      rcases sq_eq_one_iff.mp (sign_square hd q ha) with hq|hq <;> norm_num [hp,hq,hu]

def both (hd : C.d = 1) (u v : U) (hu : u*u = 1) (hv : v*v = 1) (h : Commute u v) :
    C.complexK →* U where
  toFun p := sign_map hd (.inl rfl) u hu p * sign_map hd (.inr rfl) v hv p
  map_one' := by rw [map_one,map_one,one_mul]
  map_mul' p q := by
    have he : Commute (sign_map hd (.inl rfl) u hu q) (sign_map hd (.inr rfl) v hv p) := by
      change Commute (if _ then u else 1) (if _ then v else 1)
      split <;> split <;> simp [h]
    rw [map_mul,map_mul,mul_assoc,mul_assoc,← mul_assoc _ _ (sign_map hd (.inr rfl) v hv q),
      he.eq,mul_assoc]
end CayleyTrivial

end BMSZ.Analysis.SectionTen.Moment.Cycle
