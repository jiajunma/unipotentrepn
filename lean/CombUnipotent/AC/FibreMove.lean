import CombUnipotent.AC.Summand
import CombUnipotent.Analysis.IntegralCycleTransport

/-! # Transporting a source fibre to the chosen generator -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

variable {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {y : Module.End ℂ V} {u : G}
  {i : (orbitRanks Q ys).points} {j : (orbitRanks P xs).points}
  {f f' : W →ₗ[ℂ] V} {A : Generator s ys}

abbrev project (M : Type) [AddCommGroup M] [Module (Poly V) M] (y : Module.End ℂ V) :=
  (multiple M (point y).asIdeal).mkQ

/-- A transport to a stabilizer generator, specified on module elements.
The scalar character is inserted only when taking the kernel quotient. -/
def FibreMove (v : G → M →+ M) (A : Generator s ys) (u : G) (y : Module.End ℂ V)
    (e : Fibre M y ≃ₗ[ℂ] A.space) : Prop :=
  ∀ (a : G) (b : At s A.base), b.val*u = u*a →
    ∀ x, e (project M y (v a x)) = A.action b (e (project M y x))

omit [FiniteDimensional ℂ V] in
theorem across_bijective (d : Compatible s v) {z : Module.End ℂ V}
    (h : (s.rep u).conj y = z) : Function.Bijective (across d h) := by
  have h' : (s.rep u⁻¹).conj z = y := by
    rw [map_inv,← h]
    exact (s.rep u).conj.symm_apply_apply _
  have hl : Function.LeftInverse (across d h') (across d h) := by
    intro w
    obtain ⟨x,rfl⟩ := (multiple M (point y).asIdeal).mkQ_surjective w
    rw [across_mk,across_mk,← d.mul,inv_mul_cancel,d.one]
  have hr : Function.RightInverse (across d h') (across d h) := by
    intro w
    obtain ⟨x,rfl⟩ := (multiple M (point z).asIdeal).mkQ_surjective w
    rw [across_mk,across_mk,← d.mul,mul_inv_cancel,d.one]
  exact ⟨hl.injective,hr.surjective⟩

omit [FiniteDimensional ℂ V] [IsScalarTower ℂ (Poly V) M] in
theorem rational_of_algebraic (ha : d.Algebraic) : Rational s (compactOp d) := by
  intro x
  obtain ⟨p,hp,he⟩ := ha x
  refine ⟨p,fun _ ↦ 0,hp,Regular.Expression.constant _,fun g ↦ ?_⟩
  rw [smul_zero,add_zero,he g]
  rfl

variable [Module.Finite (Poly V) M]

def generator (d : Compatible s v) (hr : Rational s (compactOp d))
    (i : (orbitRanks Q ys).points) : Generator s ys :=
  have := finite_fibre M ((orbitRanks Q ys).matrix i)
  Stabilizer.entry (regular_fibre d hr i)

theorem generator_base (d : Compatible s v) (hr : Rational s (compactOp d))
    (i : (orbitRanks Q ys).points) : (generator d hr i).base = i := rfl

theorem reduced_eq (d : Compatible s v) (hr : Rational s (compactOp d)) (ys : DualPart) :
    reducedClass d ys = ∑ i : (orbitRanks Q ys).points,
      (Stabilizer.full s (orbitRanks Q ys)).bundle (generator d hr i) := by
  apply Finset.sum_congr rfl
  intro i _
  have := finite_fibre M ((orbitRanks Q ys).matrix i)
  exact Stabilizer.read_action (regular_fibre d hr i)

theorem coordinate_move (d : Compatible s v) (hr : Rational s (compactOp d))
    (h : (s.rep u).conj y = (orbitRanks Q ys).matrix i) :
    ∃ e : Fibre M y ≃ₗ[ℂ] (generator d hr i).space, FibreMove v (generator d hr i) u y e := by
  have := finite_fibre M ((orbitRanks Q ys).matrix i)
  let e := Stabilizer.coords (Fibre M ((orbitRanks Q ys).matrix i))
  let l := LinearEquiv.ofBijective (across d h) (across_bijective d h)
  refine ⟨l.trans e,fun a b he x ↦ ?_⟩
  change e (project M _ (v u (v a x))) =
    e (Stabilizer.representation d i b (e.symm (e (project M _ (v u x)))))
  rw [e.symm_apply_apply,← d.mul,← he,d.mul]
  rfl

end BMSZ.AC.Joint
