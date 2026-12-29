import CombUnipotent.AC.DeckClass
import CombUnipotent.AC.ThetaDescent

/-! # Identifying the two projections to the matching block -/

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

variable {g : G}

theorem deck_class [IsNoetherian (Poly V) M] (hs : ClassicalCover s) (ht : ClassicalCover t)
    (c : Polarized P Q xs α β) (hL : OnGenerators L)
    (d : Compatible s v) (hr : Rational s (compactOp d))
    (hi : input Q xs ≤ Module.annihilator (Poly V) M)
    (hg : s.rep g = 1) (h2 : g*g = 1) (hc : ∀ k, g*k = k*g) :
    let ys := DualPart.momentDescent xs (finrank ℂ V)
    L (reducedClass d ys) = L (reducedClass (d.quotient (opposite_stable d hc)) ys) := by
  let h := opposite_stable d hc
  let ys := DualPart.momentDescent xs (finrank ℂ V)
  have hn := rational_sub hr h
  have hi' : output Q ys ≤ Module.annihilator (Poly V) M := hi
  have hz : ∀ x, (d.subspace h).twist g x = -x := fun x ↦
    Subtype.ext (deck_neg d hg h2 _ x.prop)
  have hc' := negative_zero hs ht c hL (d.subspace h) hn hg hz
  dsimp only
  rw [Mixed.reduced_add (Seq.sub h) hn hr (rational_quotient hr h) hi',map_add,hc',zero_add]

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι] in
theorem deck_equiv (m : PolynomialActions s t β a b) (hi : Function.Injective β)
    (d : Compatible s v) (hg : s.rep g = 1) (hc : ∀ k, g*k = k*g) :
    let h := opposite_stable d hc
    ∃ e : Theta (Poly V) (Poly W) a v ≃ₗ[Poly W] Theta (Poly V) (Poly W) a h.modulo,
      (∀ k y, e (b.action v k y) = b.action h.modulo k (e y)) ∧
      ∀ p x, e ((diagonal (Poly V) (Poly W) a v).mkQ (p ⊗ₜ[Poly V] x)) =
        (diagonal (Poly V) (Poly W) a h.modulo).mkQ
          (p ⊗ₜ[Poly V] (opposite d g).mkQ x) := by
  let h := opposite_stable d hc
  let e := quotientEquiv (h := h) (a := a) (S := Poly W) (kill_opposite d m hi hg)
  exact ⟨e,project_equivariant h b,fun _ _ ↦ rfl⟩

end BMSZ.AC.Commutative
