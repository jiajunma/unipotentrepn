import CombUnipotent.AC.ReducedLift

/-! # The exact loss on the image filtration for the full commutative lift -/

noncomputable section
namespace BMSZ.AC.Commutative
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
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
variable
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

variable (hs : ClassicalCover s) (ht : ClassicalCover t)
  (m : PolynomialActions s t β a b) (c : Polarized P Q xs α β) (hL : OnGenerators L)

variable [IsNoetherian (Poly V) M] {r : ℕ}

include hs ht m c hL

/-- Each loss is a class of an actual kernel. The maps from the lifts
of the layers need only be surjective. -/
theorem loss (d : Compatible s v) (hr : Rational s (compactOp d))
    (hp : power M (input Q xs) r = ⊥) :
    let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
    let E := Mixed.classes (dualCover t) xs
    D.valid v ∧ E.valid (b.action v) ∧ (∀ i, 0 ≤ layerLoss E b xs d i) ∧
      L (D.value v) = E.value (b.action v) + ∑ i ∈ Finset.range r, layerLoss E b xs d i := by
  let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
  let E := Mixed.classes (dualCover t) xs
  have hd : D.valid v := Mixed.domain_iff.mpr ⟨inferInstance,⟨_,hp⟩,d,hr⟩
  have ht' := target_valid hs m c d hr hp
  let p := (diagonal (Poly V) (Poly W) a v).mkQ
  let w : ThetaQuotient a v p := ThetaQuotient.identity
  have h : b.Pairs p (b.action v) := b.action_tmul v
  let I := input Q xs
  let u := preserves d xs
  have key (i : ℕ) :
      0 ≤ layerLoss E b xs d i ∧ L (D.value (u.action i)) =
        E.value (h.lower I i).modulo + layerLoss E b xs d i := by
    obtain ⟨ht₁,hv⟩ := reduced hs ht m c hL (u.action i)
      (Associated.valid_layer hd u i) (layer_killed M I i)
    rw [← hv]
    exact (exact_value E ht₁ (w.project u i) (w.project_onto u i)
      (TargetMove.project_equivariant h w u i)).2
  refine ⟨hd,ht',fun i ↦ (key i).1,?_⟩
  rw [Associated.filtration ht' (Image.part p I) (h.stable I)
    (Image.step p I) (Image.start p I w.onto) r (Image.finish p I r hp),
    Associated.powers hd u r hp,map_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (key i).2

theorem proposition_8_16 (d : Compatible s v) (hr : Rational s (compactOp d))
    (hp : power M (input Q xs) r = ⊥) :
    let D := Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V))
    let E := Mixed.classes (dualCover t) xs
    D.valid v ∧ E.valid (b.action v) ∧
      (∃ n, power (Theta (Poly V) (Poly W) a v) (output P xs) n = ⊥) ∧
      E.value (b.action v) ≤ L (D.value v) := by
  obtain ⟨hv,hw,hn,he⟩ := loss hs ht m c hL d hr hp
  refine ⟨hv,hw,c.target_bound hp,?_⟩
  rw [he]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hn i)

end BMSZ.AC.Commutative
