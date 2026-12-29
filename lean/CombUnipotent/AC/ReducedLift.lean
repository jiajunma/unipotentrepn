import CombUnipotent.AC.Commutative

/-! # Admissibility on both covers and the uniform reduced calculation -/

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

include hs ht m c hL in
theorem reduced :
    Analysis.SectionTen.Moment.Reduced
      (Mixed.classes s (DualPart.momentDescent xs (finrank ℂ V)))
      (Mixed.classes (dualCover t) xs) L b (input Q xs) := by
  intro F _ _ w hw hi
  let _ := Module.compHom F (algebraMap ℂ (Poly V))
  let _ := IsScalarTower.of_compHom ℂ (Poly V) F
  obtain ⟨hm,_,d,hr⟩ := Mixed.domain_iff.mp hw
  exact (proposition_8_12 hs ht m c hL d hr hi).2

include hs m c in
theorem target_valid (d : Compatible s v) (hr : Rational s (compactOp d))
    [Module.Finite (Poly V) M] {n : ℕ} (hp : power M (input Q xs) n = ⊥) :
    (Mixed.classes (dualCover t) xs).valid (b.action v) := by
  have C : Chart P Q α β :=
    ⟨c.dual,c.polarized,LinearMap.ker_eq_bot.mp c.injective,c.adj⟩
  have := AC.lemma_8_3 d m hs.sheets hr C c.source_map c.target_map
  have : IsNoetherian (Poly W) (Theta (Poly V) (Poly W) a v) :=
    theta_noetherian c.target_map
  exact Mixed.domain_iff.mpr ⟨this,c.target_bound hp,m.target_compatible (c := c) v,
    Joint.rational_of_algebraic (m.target_algebraic (c := c) v)⟩

end BMSZ.AC.Commutative
