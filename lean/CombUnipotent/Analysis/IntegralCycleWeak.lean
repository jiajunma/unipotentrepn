import CombUnipotent.Analysis.IntegralCycleUpper

/-! # Weak multiplicity bounds all layer ranks, even on a thickening -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

variable {K : Type*} {ρ : K → G} {xs : DualPart} {O : OrbitRanks W xs}
  (A : Indexed s O) (hn : Normal s η) (hc : Covers s ρ) {r : ℕ}
  [IsNoetherian (Poly W) M] (ha : d.Algebraic) (hm : power M (output D xs) r = ⊥)


namespace Indexed

include ha hm
theorem weak_coefficient (i : O.points) :
    forget (((A.reduced hn).associated hc).value (u ∘ ρ)) i =
      ∑ n ∈ Finset.range r, (finrank ℂ (Fibre (Layer M (output D xs) n)
        (O.matrix i)) : ℤ) := by
  have hv : (((A.reduced hn).associated hc).via ρ).valid u :=
    valid_iff.mpr ⟨inferInstance,⟨r,hm⟩,u,rfl,d,ha⟩
  have hu := preserve d xs
  change forget ((((A.reduced hn).associated hc).via ρ).value u) i = _
  rw [Associated.powers hv hu r hm,map_sum,sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  rw [(A.forgets hn).layer hc d ha hv hu n,sum_apply,Finset.sum_eq_single i.val]
  · rw [Finsupp.single_eq_same]
  · intro j _ h
    exact Finsupp.single_eq_of_ne (Ne.symm h)
  exact fun h ↦ (h i.prop).elim

theorem layer_le (i : O.points) {n : ℕ} (h : n < r) :
    (finrank ℂ (Fibre (Layer M (output D xs) n) (O.matrix i)) : ℤ) ≤
      forget (((A.reduced hn).associated hc).value (u ∘ ρ)) i := by
  rw [A.weak_coefficient hn hc ha hm i]
  exact Finset.single_le_sum (f := fun j ↦
    (finrank ℂ (Fibre (Layer M (output D xs) j) (O.matrix i)) : ℤ))
    (fun _ _ ↦ Int.natCast_nonneg _) (Finset.mem_range.mpr h)

end Indexed

omit [FiniteDimensional ℂ W] [IsNoetherian (Poly W) M] in
theorem line_of_small [Module.Finite (Poly W) M] (d : Polarized.Compatible s u)
    (h : (finrank ℂ (Fibre M y) : ℤ) ≤ 1) :
    Subsingleton (Fibre M y) ∨ ∃ χ, Nonempty (Line d y χ) := by
  have := finite_fibre M y
  rcases subsingleton_or_nontrivial (Fibre M y) with h₀|h₀
  · exact Or.inl h₀
  have h₁ := Module.finrank_pos (R := ℂ) (M := Fibre M y)
  let e : Fibre M y ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_self];omega)
  refine Or.inr ⟨fun i ↦ if hi : (s.rep i⁻¹).conj y = y then
    e (d.fibre hi (e.symm 1)) else 0,⟨⟨e,?_⟩⟩⟩
  intro i hi x
  rw [dite_eq_left hi]
  apply e.injective
  have hu : (e x) • e.symm 1 = x := by
    apply e.injective
    rw [map_smul,e.apply_symm_apply,smul_eq_mul,mul_one]
  rw [map_smul,smul_eq_mul,mul_comm,← smul_eq_mul,← map_smul,← map_smul,hu]

end BMSZ.Analysis.SectionTen.Moment.Cycle
