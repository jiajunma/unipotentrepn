import CombUnipotent.Analysis.SharpVacuum

/-! # Positive polar factors for two simultaneous classical actions -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open ClassicalSpace Symplectic Heisenberg
open Module
open scoped InnerProductSpace ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {n m l : ℕ} {a : C.realGroup} {b : D.realGroup} {hd : C.IsHoweDual D}

theorem pair_positive (d : PositiveDiagonal a n) (e : PositiveDiagonal b m)
    (X : V →ₗ[ℂ] W) (hx : X ≠ 0) (r : ℝ)
    (he : (Symplectic.pair hd a b).val X = (r:ℂ) • X) : 0 < r := by
  obtain ⟨i,hi⟩ : ∃ i, X (d.b i) ≠ 0 := by
    by_contra! h
    exact hx (d.b.ext fun i ↦ h i)
  have hy := LinearMap.congr_fun he (a.val (d.b i))
  change b.val (X (a.val.symm (a.val (d.b i)))) = (r:ℂ) • X (a.val (d.b i)) at hy
  rw [a.val.symm_apply_apply,d.eigen,map_smul,smul_smul,← Complex.ofReal_mul] at hy
  exact pos_of_mul_pos_left (Axis.positive_eigen e (X _) hi _ hy) (d.pos i).le

omit [FiniteDimensional ℂ V] in
theorem reverses {g : C.realGroup} (h : C.inverter * g * C.inverter⁻¹ = g⁻¹) (x : V) :
    g.val (C.L (g.val x)) = C.L x := by
  rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq] at h
  exact congrArg (fun u : C.realGroup ↦ u.val x) h

theorem polar_pair (F : Adapted (C.howeSpace D hd) l)
    (d : PositiveDiagonal a n) (e : PositiveDiagonal b m)
    (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
    (hb : D.inverter * b * D.inverter⁻¹ = b⁻¹) :
    Polar (turn l) (F.act (Symplectic.pair hd a b)) :=
  F.polar _ (pair_reverse a b (reverses ha) (reverses hb)) (pair_positive d e)

/-- Polar decomposition with the positive part written as a square
in the actual group, allowing a kernel in the covering projection. -/
theorem square {G : Type*} [Group G] {p : G →* C.realGroup}
    (hp : Function.Surjective p) (g : G) :
    ∃ k ∈ Kernel.compact p, ∃ t : G, g = k * (t*t) ∧
      C.inverter * p t * C.inverter⁻¹ = (p t)⁻¹ ∧ Nonempty (PositiveDiagonal (p t) (finrank ℂ V)) := by
  obtain ⟨k,b,hk,hg,_,hi,hd,_⟩ := C.polar_decomposition (p g)
  obtain ⟨d⟩ := hd 1
  obtain ⟨u,hu⟩ := hp (d.power (1/2))
  refine ⟨g*(u*u)⁻¹,?_,u,by group,?_,?_⟩
  · change (p _).val ∈ C.compactGroup
    rw [map_mul,map_inv,map_mul,hu,d.power_square,hg,mul_inv_cancel_right]
    exact hk
  · rw [hu,d.power_conj (hi 1)]
  · rw [hu]
    exact ⟨d.diagonal _⟩

end BMSZ.Analysis.Sharp
