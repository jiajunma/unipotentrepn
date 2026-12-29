import CombUnipotent.Theory.JAMSDilation
import CombUnipotent.Theory.JAMSGenerators
import CombUnipotent.Theory.JAMSScalarKernel
import CombUnipotent.Theory.JAMSScalarKernelProofs
import CombUnipotent.Analysis.IntegralGradedAverages

/-! # Triviality of the positive real center on the actions in JAMS (2.2) -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.SplitCenter

open Matrix UniversalEnvelopingAlgebra Analysis Orbit

/-- The identity matrix belongs to the invariant part of the central kernel
at all type A half-neutral parameters. No choice of a maximal ideal is needed. -/
theorem identity_in_kernel {n : ℕ} {xs : DualPart} (hs : xs.sum = n)
    (x : Family.linear.Lie n) (hx : x.val = 1) :
    ι ℂ x ∈ Family.linear.kernel n (linearValues xs) := by
  have hl : (linearValues xs).length = n := (neutral_length xs).trans hs
  have hz : (∑ i : Fin n, (linearValues xs).getD i.val 0) = 0 :=
    (weight_entry_sum _ hl).trans (neutral_sum xs)
  exact ⟨Family.central_generator x (identity_bracket x hx), fixed_scalar_generator x hx,
    verma_scalar_generator _ x hx (linear_weight_scalar _ hl hz (linear_rho_sum n) x hx)⟩

/-- Differentiate translated scalar coefficients of the given action. The
defining matrix identifies the Lie algebra element without a basis change. -/
theorem scalar_action {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {xs : DualPart} {X : Action G} (h : SpecialA m xs X) (c : ℝ → G)
    (hc : OpenCell.Compact.Direction c)
    (hm : ∀ t i j, m (c t) i j = (Real.exp t : ℂ) * (1 : Mat n) i j) (t : ℝ) :
    X.act (c t) = 1 := by
  obtain ⟨hv, _, d, hcw, hd, hk⟩ := h
  obtain ⟨x, hx, hder⟩ := hd c hc
  have h1 : x.val = 1 := by
    apply Matrix.ext
    intro i j
    have ht := hx i j
    simp_rw [hm] at ht
    exact ht.unique (exp_entry_derivative _)
  have hzero := killed_scalar_generator hk x (identity_in_kernel
    ((Counting.ComplexGroups.valid_A _ _).mp hv).2.2 x h1)
  have : PolynormableSpace ℂ X.V := hcw.1
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  refine operator_of_coefficients X c hc.zero ?_ t
  intro v L
  refine constant_coefficient (fun t ↦ L (X.act (c t) v)) ?_
  intro s
  apply derivative_from_shift
  rw [← coefficient_shift X c hc.add v L s]
  simpa only [hzero, map_zero] using hder (X.act (c s) v) L

end BMSZ.Theory.Paper.JAMS.SplitCenter
