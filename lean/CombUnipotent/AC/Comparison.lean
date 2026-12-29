import CombUnipotent.AC.LayerLoss

/-! # Both commutative theta propositions over the actual orbit ideals -/

noncomputable section
namespace BMSZ.AC.Commutative
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
variable [SMulCommClass (Poly V) (Poly W) (Pol ι)]

def OnReduced (s : Cover G Q) (t : Cover H P) (xs : DualPart)
    (b : TargetMove (Poly V) (Poly W) H a)
    (L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs) : Prop :=
  let ys := DualPart.momentDescent xs (finrank ℂ V)
  let D := Mixed.classes s ys
  let E := Mixed.classes (dualCover t) xs
  ∀ {N : Type} [AddCommGroup N] [Module (Poly V) N] [Module ℂ N]
    [IsScalarTower ℂ (Poly V) N] [Module.Finite (Poly V) N] {w : G → N →+ N},
    ∀ d : Compatible s w, Mixed.LocallyAlgebraic s (compactOp d) →
    sliceIdeal Q ys ≤ Module.annihilator (Poly V) N →
    D.valid w ∧ E.valid (b.action w) ∧
      (∃ n, power (Theta (Poly V) (Poly W) a w) (sliceIdeal P xs) n = ⊥) ∧
      E.value (b.action w) = L (D.value w)

def OnBounded (s : Cover G Q) (t : Cover H P) (xs : DualPart)
    (b : TargetMove (Poly V) (Poly W) H a)
    (L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs) : Prop :=
  let ys := DualPart.momentDescent xs (finrank ℂ V)
  let D := Mixed.classes s ys
  let E := Mixed.classes (dualCover t) xs
  ∀ {N : Type} [AddCommGroup N] [Module (Poly V) N] [Module ℂ N]
    [IsScalarTower ℂ (Poly V) N] [Module.Finite (Poly V) N] {w : G → N →+ N},
    ∀ d : Compatible s w, Mixed.LocallyAlgebraic s (compactOp d) →
    Mixed.OnSlice Q N → (∃ m, power N (sliceIdeal Q ys) m = ⊥) →
    D.valid w ∧ E.valid (b.action w) ∧
      (∃ n, power (Theta (Poly V) (Poly W) a w) (sliceIdeal P xs) n = ⊥) ∧
      E.value (b.action w) ≤ L (D.value w)

/-- A single positive map for every module. The comparison uses the
commutative lift formed with the two specified polynomial actions. -/
def Comparison (s : Cover G Q) (t : Cover H P) (xs : DualPart)
    (b : TargetMove (Poly V) (Poly W) H a) : Prop :=
  ∃! L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs,
    Monotone L ∧ OnGenerators L ∧ OnReduced s t xs b L ∧ OnBounded s t xs b L

variable [IsScalarTower ℂ (Poly V) (Pol ι)] [IsScalarTower ℂ (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) ℂ (Pol ι)]
variable (hs : ClassicalCover s) (ht : ClassicalCover t)
  (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β) (hL : OnGenerators L)

include hs ht m c

include hL in
theorem reduced_slice (hx : (shape P xs).Nonempty) : OnReduced s t xs b L := by
  dsimp only [OnReduced]
  intro N _ _ _ _ _ w d hr hi
  rw [slice_rank (descent_nonempty c.dual c.regular hx)] at hi
  obtain ⟨hv,hw,he⟩ := proposition_8_12 hs ht m c hL d ((Mixed.local_iff hs).mp hr) hi
  refine ⟨hv,hw,?_,he⟩
  rw [slice_rank hx]
  exact ((Mixed.domain _ _ _).mp hw).2.1

include hL in
theorem bounded_slice (hx : (shape P xs).Nonempty) : OnBounded s t xs b L := by
  dsimp only [OnBounded]
  intro N _ _ _ _ _ w d hr hn hp
  rw [slice_rank (descent_nonempty c.dual c.regular hx)] at hp
  rw [slice_rank hx]
  have := hn.noetherian
  exact proposition_8_16 hs ht m c hL d ((Mixed.local_iff hs).mp hr) hp.choose_spec

theorem comparison (hx : (shape P xs).Nonempty) : Comparison s t xs b := by
  obtain ⟨L,⟨hl,hL⟩,hu⟩ := Joint.positive_map hs ht c m
  exact ⟨L,⟨hl,hL,reduced_slice hs ht m c hL hx,bounded_slice hs ht m c hL hx⟩,
    fun _ h ↦ hu _ ⟨h.1,h.2.1⟩⟩

end BMSZ.AC.Commutative
