import CombUnipotent.Analysis.SymplecticAxis

/-! # Positivity on the middle group without choices of lifted paths -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology


open Module ClassicalSpace
open Heisenberg.TensorIdentification
namespace Axis

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
    {n l : ℕ} {a : D.realGroup}

theorem positive_eigen (d : PositiveDiagonal a n) (v : W) (hv : v ≠ 0) (r : ℝ)
    (he : a.val v = (r:ℂ) • v) : 0 < r := by
  by_contra! hn
  apply hv
  apply d.b.ext_elem
  intro i
  simpa using d.coord_eigen he i (ne_of_gt (lt_of_le_of_lt hn (d.pos i)))

theorem right_polar {h : C.IsHoweDual D} (F : Adapted (C.howeSpace D h) l)
    (d : PositiveDiagonal a n) (hi : D.inverter * a * D.inverter⁻¹ = a⁻¹) :
    Polar (turn l) (F.act (pair h 1 a)) := by
  rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq] at hi
  apply F.polar
  · exact pair_reverse (hd := h) 1 a (fun _ ↦ rfl) fun y ↦
      congrArg (fun u : D.realGroup ↦ u.val y) hi
  · intro X hx r he
    obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hx
    exact positive_eigen d (X x) hx r (LinearMap.congr_fun he x)

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (A : Oscillator (G × H) l) (p : H →* D.realGroup)
  (hf : ∀ k ∈ Kernel.compact p, (A.atPoint (1,k)).op (Vacuum.vector l) = Vacuum.vector l)

include hf in
theorem inv_compact (g h : H) (hg : g ∈ Kernel.compact p) (hh : h ∈ Kernel.compact p)
    (x : H) : A.vacuum (1,g*x*h) = A.vacuum (1,x) := by
  have he : ((1:G),g*x*h) = (1,g)*(1,x)*(1,h) := by simp
  rw [he,Oscillator.vacuum_eq,A.mul,hf h hh,A.mul,← hf g hg,(A.atPoint (1,g)).iso,hf g hg,
    Oscillator.vacuum_eq]

include hf in
theorem on_fibre {x y : H} (he : p x = p y) : A.vacuum (1,x) = A.vacuum (1,y) := by
  have hx : x * y⁻¹ ∈ Kernel.compact p := by
    change (p _).val ∈ D.compactGroup
    rw [map_mul,map_inv,he,mul_inv_cancel]
    exact D.compactGroup.one_mem
  simpa using inv_compact A p hf _ _ hx (Kernel.compact p).one_mem y

include hf in
theorem real_value (hp : Function.Surjective p) (x : H)
    (hi : D.inverter * p x * D.inverter⁻¹ = (p x)⁻¹) :
    star (A.vacuum (1,x)) = A.vacuum (1,x) := by
  obtain ⟨k,hk⟩ := hp D.inverter
  have hc : k ∈ Kernel.compact p := by
    change (p _).val ∈ D.compactGroup
    rw [hk]
    exact D.inverter_compact
  have he : p (k*x*k⁻¹) = p x⁻¹ := by rw [map_mul,map_mul,map_inv,hk,hi,map_inv]
  calc
    _ = A.vacuum (1,x⁻¹) := by
      rw [Oscillator.vacuum_eq,Oscillator.vacuum_eq,
        ← (A.atPoint (1,x)).iso ((A.atPoint (1,x⁻¹)).op _),← A.mul,
        show ((1:G),x) * (1,x⁻¹) = 1 by simp,A.one,pairing_wave,pairing_wave,
        ← starRingEnd_apply,inner_conj_symm]
    _ = A.vacuum (1,k*x*k⁻¹) := (on_fibre A p hf he).symm
    _ = _ := inv_compact A p hf _ _ hc ((Kernel.compact p).inv_mem hc) _

include hf in
theorem vacuum_positive [FiniteDimensional ℂ W]
    {h : C.IsHoweDual D} (F : Adapted (C.howeSpace D h) l)
    (hp : Function.Surjective p)
    (ht : ∀ g x z, (A.atPoint (1,g)).sym (point x z) = point (F.act (pair h 1 (p g)) x) z)
    (g : H) : ∃ t : ℝ, 0 < t ∧ A.vacuum (1,g) = t := by
  obtain ⟨k,b,hk,hg,_,hi,hd,_⟩ := D.polar_decomposition (p g)
  obtain ⟨d⟩ := hd 1
  obtain ⟨u,hu⟩ := hp (d.power (1/2))
  have hc : g*(u*u)⁻¹ ∈ Kernel.compact p := by
    change (p _).val ∈ D.compactGroup
    rw [map_mul,map_inv,map_mul,hu,d.power_square,hg,mul_inv_cancel_right]
    exact hk
  have he := inv_compact A p hf _ _ hc (Kernel.compact p).one_mem (u*u)
  rw [inv_mul_cancel_right,mul_one] at he
  have hv : D.inverter * p u * D.inverter⁻¹ = (p u)⁻¹ := by rw [hu,d.power_conj (hi 1)]
  have hv' := real_value A p hf hp u hv
  rw [Oscillator.vacuum_eq] at hv'
  have hu' : Nonempty (PositiveDiagonal (p u) (finrank ℂ W)) := by rw [hu]; exact ⟨d.diagonal _⟩
  rw [he,Oscillator.vacuum_eq,show ((1:G),u*u) = (1,u)*(1,u) by simp,A.mul]
  exact of_polar _ (right_polar F hu'.some hv) (ht u) hv'

end Axis

end BMSZ.Analysis.Symplectic
