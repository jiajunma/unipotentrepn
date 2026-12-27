import CombUnipotent.Analysis.IntegralLeviSignMap

/-! # Projective triviality on the kernel of the orthogonal determinants -/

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

theorem orthogonal (hd : C.d = 1) (hε : C.ε = 1) (h : CayleyTrivial χ)
    (r : C.complexK) (hp : gradeDet C r.val 1 = 1) (hn : gradeDet C r.val (-1) = 1) :
    χ r = 1 := by
  obtain ⟨u,hu,_,hu',he₁⟩ := choose_reflection hd hε h 1
  obtain ⟨v,hv,⟨y,hy⟩,_,he₂⟩ := choose_reflection hd hε h (-1)
  have huv : Commute u v := hy ▸ hu' y
  let θ : C.complexK →* U := both hd u v hu hv huv
  have he (a : ℂ) (ha : a = 1 ∨ a = -1) (x : V) (hg : C.S x = a • x) (hx : C.B x x ≠ 0) :
      χ (reflect hd hε hg hx) = θ (reflect hd hε hg hx) := by
    let z := reflect hd hε hg hx
    change χ z = (if gradeDet C z.val 1 = -1 then u else 1) *
      (if gradeDet C z.val (-1) = -1 then v else 1)
    rcases ha with rfl|rfl
    · rw [he₁ x hg hx,reflect_grade,reflect_grade];norm_num
    rw [he₂ x hg hx,reflect_grade,reflect_grade];norm_num
  suffices eq : χ = θ by
    rw [eq]
    change (if gradeDet C r.val 1 = -1 then u else 1) *
      (if gradeDet C r.val (-1) = -1 then v else 1) = 1
    rw [hp,hn]
    norm_num
  apply agree fixed
  intro p
  by_cases hn : ∀ v : V, ∀ a : ℂ, a = 1 ∨ a = -1 → C.S v = a • v →
      C.B (p.val v - v) (p.val v - v) = 0
  · have hi := radical hd hε p hn
    have hn' : (p.val.toLinearMap - 1)^2 = 0 := by
      rw [pow_two]
      apply LinearMap.ext
      intro x
      change p.val (p.val x - x) - (p.val x - x) = 0
      exact sub_eq_zero.mpr (hi x)
    left
    change χ p = (if gradeDet C p.val 1 = -1 then u else 1) *
      (if gradeDet C p.val (-1) = -1 then v else 1)
    rw [h p (NoMinus.unipotent ⟨2,hn'⟩),gradeDet,gradeDet,
      det_square (fun x _ ↦ hi x) (grade_stable p 1),
      det_square (fun x _ ↦ hi x) (grade_stable p (-1))]
    norm_num
  push Not at hn
  obtain ⟨x,a,ha,hx,hz⟩ := hn
  let q := reflect hd hε (diff_grade hx p) hz
  refine Or.inr ⟨q,he a ha _ _ hz,lt_of_le_of_ne ?_ ?_⟩
  · intro y hy
    have hh := mem_fixed.mp hy
    have hb : C.B (p.val x - x) y = 0 := by
      rw [BilinForm.sub_left,show C.B (p.val x) y = _ from
        (congrArg (C.B (p.val x)) hh.symm).trans (Graded.Levi.isometry p x y),sub_self]
    rw [mem_fixed]
    change q.val (p.val y) = y
    rw [hh,reflect_apply,hb,mul_zero,zero_smul,add_zero]
  intro hf
  have hi : x ∈ fixed (q*p) := mem_fixed.mpr
    (move hd hε (diff_grade hx p) (Graded.Levi.isometry p x x) hz)
  have h' := mem_fixed.mp (show x ∈ fixed p by rwa [hf])
  exact hz (by rw [h',sub_self,map_zero])

theorem trivial (h : CayleyTrivial χ) (r : C.complexK)
    (ht : C.d = 1 → C.ε = 1 → ∀ a : ℂ, a = 1 ∨ a = -1 → gradeDet C r.val a = 1) :
    χ r = 1 := by
  rcases C.d_cases with hd|hd
  · rcases C.ε_cases with hε|hε
    · exact orthogonal hd hε h r (ht hd hε _ (.inl rfl)) (ht hd hε _ (.inr rfl))
    exact alternating_trivial hd hε h r
  exact linear_trivial hd h r

end CayleyTrivial

end BMSZ.Analysis.SectionTen.Moment.Cycle
