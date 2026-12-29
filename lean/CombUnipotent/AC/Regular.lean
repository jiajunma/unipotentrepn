import CombUnipotent.AC.Boundary
import CombUnipotent.AC.Length
import CombUnipotent.AC.Upper

/-! # Regular boundedness and the algebraic upper bound

The source uses only the easy closure inclusion. The reverse closure
inclusion is required on the target. The PBW comparison is used on both
sides. We also record the full quotient length input separately.
-/

noncomputable section
namespace BMSZ
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit LocalAssumptions
open scoped Cayley.KS.Fibres

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}

/-- Howe's algebraic finite length assertion on this polynomial model, issue 50. -/
class LocalAssumptions.FockLength (Z : AC.Model s t α β b) : Prop where
  finite : AC.AlgebraicLength Z

namespace AC
variable {xs : DualPart} (Z : Model s t α β b)

omit [FiniteDimensional ℂ V] in
include Z in
theorem Model.polar (h : DualPart.RegularDescent xs (finrank ℂ V))
    (hx : (shape P xs).Nonempty) : Polarized P Q xs α β :=
  ⟨Z.chart.dual,Z.onto,LinearMap.ker_eq_bot.mpr Z.chart.injective,Z.chart.adj,
    h,hx.choose_spec.2.size,Z.src,Z.tgt⟩

theorem regular_inclusion (hd : P.IsHoweDual Q)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hx : (shape P xs).Nonempty) :
    P.momentRight Q ⁻¹' shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V)) ⊆
      P.momentLeft Q ⁻¹' shapeClosure P xs := by
  rw [closure_eq hx]
  intro f hf
  exact ⟨left_skew hd f,Below.transfer _ _ h hx.choose_spec.2.size (closure_rank Q _ hf).2⟩

omit [FiniteDimensional ℂ W] in
/-- The ideal cut out by the actual full orbit closure agrees on the
Cartan slice with the rank ideal for any occurring diagram. -/
theorem slice_rank {ys : DualPart} (hy : (shape Q ys).Nonempty) :
    sliceIdeal Q ys = output Q ys :=
  slice_eq Q ys (closure_order Q ys hy)

omit [FiniteDimensional ℂ W] in
theorem rank_power {ys : DualPart} {N : Type} [AddCommGroup N] [Module (Poly V) N]
    {m : ℕ} (hp : power N (sliceIdeal Q ys) m = ⊥) :
    power N (output Q ys) m = ⊥ := by
  have hi : output Q ys ≤ sliceIdeal Q ys :=
    fun _ h x hx hy ↦ h x hx (closure_rank Q _ hy).2
  apply Cycle.power_iff.mpr
  refine le_trans ?_ (Cycle.power_iff.mp hp)
  clear hp
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mono ih hi

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)]

include Z in
/-- JAMS Lemma 8.8 with the actual slice ideals and uniform exponent. -/
theorem Model.lemma_8_8
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hx : (shape P xs).Nonempty) :
    ∃ l, ∀ {N : Type} [AddCommGroup N] [Module (Poly V) N] (u : G → N →+ N) (m : ℕ),
      power N (sliceIdeal Q (DualPart.momentDescent xs (finrank ℂ V))) m = ⊥ →
        power (Theta (Poly V) (Poly W) a u) (sliceIdeal P xs) (l*m) = ⊥ :=
  Z.lemma_8_5 (regular_inclusion Z.chart.dual h hx)

variable [IsScalarTower ℂ (Poly V) (Pol ι)] [IsScalarTower ℂ (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) ℂ (Pol ι)]

/-- Regular 8.5 and the matched-sheet comparison of 8.17. The right hand
side is evaluated as the sum of the geometric readings of every ideal layer.
The factorization through the source class is the subject of issue 56. -/
def RegularBound (xs : DualPart) : Prop :=
  ClassicalCover s → ClassicalCover t →
  Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature →
  ∀ h : DualPart.RegularDescent xs (finrank ℂ V), ∀ hx : (shape P xs).Nonempty,
    ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.FiniteLength →
      M.bounded (DualPart.momentDescent xs (finrank ℂ V)) →
      (∃ T : HC t (Z.Full M), Z.Realizes M T ∧ T.FiniteLength ∧ T.bounded xs) ∧
      (Matched s M.K →
        ∀ (F : Layers V X) (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u)),
          let B := (Z.presentation M ha).raising Z.onto Z.tgt
          let E := classes (dualCover t) xs
          ∃ m, power F.Gr (input Q xs) m = ⊥ ∧
            ∃ hT : Good B.layers (Z.K M),
              (∃ n, power B.layers.Gr (output P xs) n = ⊥) ∧ E.valid hT.graded ∧
              E.value hT.graded ≤
                (table t xs).upper Z.actions (Z.polar h hx) (M.compatible hF ha) m)

theorem Model.regular_bound [FockLength Z]
    [GradedSupport s (DualPart.momentDescent xs (finrank ℂ V))] [GradedSupport t xs] :
    RegularBound Z xs := by
  intro hs ht hv h hx X _ _ M hl hm
  have hy := descent_nonempty Z.chart.dual h hx
  constructor
  · obtain ⟨T,hr,hT⟩ := FockLength.finite (Z := Z) hs ht hv X M hl
    exact ⟨T,hr,hT,Z.bounded_of_realizes hs ht hy hx (regular_inclusion Z.chart.dual h hx)
      M hl hm T hr hT⟩
  intro hk F hF ha
  obtain ⟨m,hp⟩ := (GradedSupport.compare (s := s)
    (xs := DualPart.momentDescent xs (finrank ℂ V)) hs hy X M hl F hF ha).mp hm
  rw [slice_rank hy] at hp
  exact ⟨m,hp,Model.theorem_8_17 M hF ha Z (Z.polar h hx) hs.sheets hk hp⟩

end AC
end BMSZ
