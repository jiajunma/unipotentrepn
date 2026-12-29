import CombUnipotent.AC.BundleCycle

/-! # The finite sum of bundles on all ideal layers and restriction to the open locus -/

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] {v : G → M →+ M}

open Orbit.Levi
variable [Module ℂ M] [IsScalarTower ℂ (Poly V) M]

section
variable [IsNoetherian (Poly V) M] (hs : ClassicalCover s)
  (d : Compatible s v) (hr : Rational s (compactOp d))

def layerBundle (n : ℕ) (i : (orbitRanks Q xs).points) : onOrbit s xs :=
  have : Module.Finite (Poly V) (power M (output Q xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  ordinary hs (d.layer (preserve d xs) n) (rational_layer hr _ _) i

/-- The coefficient of each open orbit is the sum over every ordinary
fibre of every successive ideal layer, including the empty sum. -/
theorem layers {m : ℕ} (hp : power M (output Q xs) m = ⊥) :
    cycle hs xs v =
      ∑ n ∈ Finset.range m, ∑ i, pureBundle (orbitBundles s xs) (layerBundle hs d hr n i) := by
  have hv : (Mixed.classes s xs).valid v := Mixed.domain_iff.mpr ⟨inferInstance,⟨_,hp⟩,d,hr⟩
  rw [cycle,Mixed.layers d hv hp,map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have : Module.Finite (Poly V) (power M (output Q xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact ordinary_sum hs _ (rational_layer hr (preserve d xs) n) xs

end

/-- JAMS Lemma 8.13 in the algebraic bundle group, on the actual base change. -/
theorem lemma_8_13 [Module.Finite (Poly V) M]
    (hx : (shape Q xs).Nonempty) (hs : ClassicalCover s)
    (d : Compatible s v) (hr : Mixed.LocallyAlgebraic s (compactOp d)) (h : Mixed.OnSlice Q M)
    (hp : ∃ n, power M (sliceIdeal Q xs) n = ⊥) (ho : DescendsOnOpen Q xs M) :
    let I := sliceIdeal Q xs
    let T := ((Poly V ⧸ I) ⊗[Poly V] M)
    ∃ w : G → T →+ T,
      (∀ g (p : Poly V) x, w g (Ideal.Quotient.mk I p ⊗ₜ[Poly V] x) =
        Ideal.Quotient.mk I (MvPolynomial.rename (conjugate (s.rep g⁻¹)) p) ⊗ₜ[Poly V] v g x) ∧
      (Mixed.classes s xs).valid v ∧ (Mixed.classes s xs).valid w ∧
        cycle hs xs v = cycle hs xs w := by
  obtain ⟨w,ha,hv,hw,eq⟩ := Mixed.tensor_8_13 hx hs d hr h hp ho
  exact ⟨w,ha,hv,hw,congrArg (extend hs xs) eq⟩

end BMSZ.AC.Bundles
