import CombUnipotent.Analysis.IntegralLeviChart

/-! # Detecting the Cayley domain on the primitive factors -/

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

section
omit [FiniteDimensional ℂ V]

theorem NoMinus.one : NoMinus (1 : V ≃ₗ[ℂ] V) := by
  intro v h
  have he : (2:ℂ) • v = 0 := by rw [two_smul];exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp he).resolve_left two_ne_zero

theorem NoMinus.unipotent (h : IsNilpotent (g.toLinearMap - 1)) : NoMinus g := by
  intro v hv
  let N := g.toLinearMap - 1
  have hn : N v = (-2:ℂ) • v := by
    change g v - v = _
    rw [hv,neg_smul,two_smul];abel
  have he (n : ℕ) : (N^n) v = (-2:ℂ)^n • v := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul,one_apply_eq_self]
    | succ n ih =>
      rw [pow_succ,mul_apply_eq_comp,hn,map_smul,ih,smul_smul,← pow_succ']
  obtain ⟨n,hn⟩ := h
  have hu := (he n).symm
  rw [show N^n = 0 from hn,LinearMap.zero_apply] at hu
  exact (smul_eq_zero.mp hu).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr two_ne_zero))

theorem noMinus_retract (g : isotropy C H.X)
    (h : ∀ i : Fin l, NoMinus (H.retract g i).val) : NoMinus g.val := by
  have hu : Central C H.X g.val := g.prop.2
  have hh (v : V) (hv : g.val v = -v) (hx : H.X v = 0) : v = 0 := by
    have hh : ∀ n ≤ l, v ∈ LinearMap.range (H.X^n) := by
      intro n hn
      induction n with
      | zero => exact ⟨v,by simp⟩
      | succ n ih =>
        have he := ih (by omega)
        let i : Fin l := ⟨n,hn⟩
        apply (H.entry_zero hx i he).mp
        apply h i
        change (H.proj g.prop.1 hu i).val (H.entry i v) = _
        rw [← H.proj_end g.prop.1 hu i hx he,hv,map_neg]
    have he := hh l le_rfl
    rw [H.power,range_zero] at he
    exact he
  have ha (n : ℕ) (v : V) (hv : g.val v = -v) (hx : (H.X^n) v = 0) : v = 0 := by
    induction n generalizing v with
    | zero => simpa using hx
    | succ n ih =>
      apply hh v hv
      rw [pow_succ,mul_apply_eq_comp] at hx
      exact ih _ (by rw [← hu.commute,hv,map_neg]) hx
  exact fun v hv ↦ ha l v hv (by rw [H.power,LinearMap.zero_apply])

theorem noMinus_factor (i : Fin l) {p : (D.M i).space.complexK}
    (h : NoMinus p.val) : NoMinus (H.factor i p).val := by
  apply noMinus_retract H
  intro j
  rw [show H.retract (H.factor i p) = Pi.mulSingle i p from H.retract_insert _]
  by_cases e : j = i
  · subst j
    rw [Pi.mulSingle_eq_same]
    exact h
  rw [Pi.mulSingle_eq_of_ne e]
  exact NoMinus.one

def CayleyTrivial (χ : C.complexK →* U) := ∀ g : C.complexK, NoMinus g.val → χ g = 1

end

theorem by_increase (F : C.complexK → Submodule ℂ V)
    (h : ∀ g, χ g = 1 ∨ ∃ z, χ z = 1 ∧ F g < F (z*g)) (g) : χ g = 1 := by
  suffices aux : ∀ n : ℕ, ∀ g, finrank ℂ V ≤ finrank ℂ (F g) + n → χ g = 1 by
    exact aux _ g (Nat.le_add_left _ _)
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
    rwa [map_mul,he,one_mul] at hu

end BMSZ.Analysis.SectionTen.Moment.Cycle
