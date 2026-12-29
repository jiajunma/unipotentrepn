import CombUnipotent.AC.Domain

/-! # Positivity and exactness on ordinary fibres with both central characters -/

noncomputable section
namespace BMSZ.AC.Mixed
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {L M N : Type} [AddCommGroup L] [Module (Poly V) L] [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {u : G → L →+ L} {v : G → M →+ M} {w : G → N →+ N}

variable [Module ℂ L] [IsScalarTower ℂ (Poly V) L]
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {d : Compatible s v} {dl : Compatible s u} {dr : Compatible s w}

theorem reduced_zero (d : Compatible s v)
    (h : ∀ i : (orbitRanks Q xs).points, Subsingleton (Fibre M ((orbitRanks Q xs).matrix i))) :
    reducedClass d xs = 0 := by
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  have := h i
  unfold Stabilizer.read
  split
  · exact Stabilizer.ofAction_zero _
  exact rfl

theorem reduced_pos [Module.Finite (Poly V) M] (hr : Rational s (compactOp d)) (xs : DualPart) :
    0 ≤ reducedClass d xs := by
  refine Finset.sum_nonneg (fun i _ ↦ ?_)
  have := finite_fibre M ((orbitRanks Q xs).matrix i)
  rw [Stabilizer.read_action (regular_fibre d hr i)]
  exact Stabilizer.ofAction_nonneg _

/-- The second coefficient on the cover does not change the point
ideal calculation. Only the stabilizer regularity proof uses it. -/
theorem reduced_add [IsNoetherian (Poly V) M] (e : Seq (S := Poly V) u v w)
    (hl : Rational s (compactOp dl)) (hm : Rational s (compactOp d))
    (hr : Rational s (compactOp dr)) (hi : output Q xs ≤ Module.annihilator (Poly V) M) :
    reducedClass d xs = reducedClass dl xs + reducedClass dr xs := by
  have := isNoetherian_of_injective e.j e.inj
  have := Module.Finite.of_surjective e.q e.onto
  unfold reducedClass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  let O := orbitRanks Q xs
  have := finite_fibre L (O.matrix i)
  have := finite_fibre M (O.matrix i)
  have := finite_fibre N (O.matrix i)
  rw [Stabilizer.read_action (regular_fibre d hm i),
    Stabilizer.read_action (regular_fibre dl hl i),Stabilizer.read_action (regular_fibre dr hr i)]
  let J := (orbitRanks_placed Q xs).index s
  exact Stabilizer.ofAction_add _ _ _ (e.fibre dl d dr (J.slice i) (O.column i i.prop) hi
    (ι := Subtype.val) (Stabilizer.fixed i))

end BMSZ.AC.Mixed
