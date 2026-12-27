import CombUnipotent.Cartans.RealMatrixPacketBelow

/-! # The integral character from leading coefficients alone -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (ρ : Representation ℂ G V)
  (b : Basis T.Space ℂ V) (r : T.C → ℕ)

theorem previous_zero {x z : T.Space} {v : V} (hz : r x.1 ≤ r z.1)
    (hv : v ∈ T.previous b r x) : b.repr v z = 0 := by
  change v ∈ LinearMap.ker (b.coord z)
  apply (Submodule.span_le.mpr ?_ : T.previous b r x ≤ _) hv
  rintro _ ⟨y,hy,rfl⟩
  have hn : z ≠ y := by rintro rfl; exact (not_lt.mpr hz) hy
  simp [hn]

theorem integral_diagonal {g : G} (h : T.IntegralStep ρ b r g) (x : T.Space) :
    b.repr (ρ g (b x)) x = (T.row x.1).line.weight x.2 (T.incl g) := by
  have he := T.previous_zero b r (z := x) le_rfl (h x)
  rw [map_sub, map_smul, sub_apply, sub_eq_zero, smul_apply, smul_eq_mul,
    Basis.repr_self, Finsupp.single_apply] at he
  rw [he]
  by_cases hf : (T.row x.1).line.move (T.incl g) x.2 = x.2
  · have hm : T.shift (T.incl g) x = x := congrArg (Sigma.mk x.1) hf
    rw [ite_eq_left hm.symm, mul_one, T.scalar_return hm]
  · have hn : x ≠ T.shift (T.incl g) x := fun h ↦ hf (eq_of_heq (Sigma.mk.inj h.symm).2)
    rw [ite_eq_right hn, mul_zero, Line.weight_moved _ hf]

theorem integral_character {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hs : ∀ g ∈ S, T.IntegralStep ρ b r g) : T.Standard ρ := by
  let _ : Finite G := Finite.of_injective T.incl T.inj
  intro g
  let _ : ∀ c : T.C, Fintype (T.fullRow c).line.Points := fun _ ↦ Fintype.ofFinite _
  change LinearMap.trace ℂ V (ρ g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  rw [← T.row_trace]
  change _ = (T.fullRow c).line.induced.character (T.incl g)
  refine Eq.trans ?_ ((T.fullRow c).line.fixed_formula (T.incl g)).symm
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  exact T.integral_diagonal ρ b r (T.integral_generated ρ b r hS hs g) ⟨c,x⟩

theorem standard_iff_integral_steps [FiniteDimensional ℂ V]
    {S : Set G} (hS : Subgroup.closure S = ⊤) :
    T.Standard ρ ↔ ∃ B : Basis T.Space ℂ V, ∀ g ∈ S, T.IntegralStep ρ B r g := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := T.exact_basis ρ ((T.standard_iff_integral_module ρ).mp h)
    exact ⟨B,fun g _ x ↦ by rw [hB, sub_self]; exact Submodule.zero_mem _⟩
  · rintro ⟨B,hB⟩
    exact T.integral_character ρ B r hS hB

end BMSZ.Counting.Cartans.OrbitTable
