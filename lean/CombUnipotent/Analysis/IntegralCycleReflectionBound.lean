import CombUnipotent.Analysis.IntegralCycleReflectionUpper
import CombUnipotent.Analysis.IntegralPolarBound

/-! # The three inequalities of (10.2) on graded modules -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS
open scoped Classical Fibres

universe u
variable {H W : Type} [Group H] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {t : PolarOrbit.Cover H P} {xs : DualPart} {O : OrbitRanks W xs}
  (J : Indexed (dualCover t) O) {L : Type*} {τ : L → H} (hτ : Covers (dualCover t) τ)
  {η : H →* ℂ} (hη : Normal (dualCover t) η)
  {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ι : Type u} [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) H a}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  (U : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
  {X : Type u} {K D I Λ : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [Group K] [Group D] [Fintype I] {F : Layers V X} {p : Paths V D I}
  {i : K →* D} {r : D → X →L[ℂ] X} {D₀ : Fock.Joint F ι Λ K}
  {v : G → F.Gr →+ F.Gr} {d : Compatible s v} {m : ℕ}
  {A B : Type u} [AddCommGroup A] [Module (Poly W) A] [AddCommGroup B] [Module (Poly W) B]
  {x : L → A →+ A} {y : L → B →+ B}

/-- Theorem 8.17 simultaneously on the full and marked cycles, followed by
the graded projections from the algebraic to the smooth and integral lifts. -/
theorem graded (ha : d.Algebraic) (k : K → G) (hk : Covers s k)
    (hF : Layers.Good p i r F) (he : ∀ g, v (k g) = hF.compact g)
    (R : Fock.Representation hF D₀ (b.along k)) (hm : power F.Gr (input Q xs) m = ⊥)
    (q : (R.layers α β c.target_map).Gr →ₗ[Poly W] B) (hq : Function.Surjective q)
    (eq : ∀ l z, q (R.action α β c.source_map c.target_map (τ l) z) = y l (q z))
    (f : B →ₗ[Poly W] A) (hf : Function.Surjective f) (ef : ∀ l w, f (y l w) = x l (f w)) :
    Valid (dualCover t) τ xs x ∧
    Comparison (classes J hτ x y ((R.action α β c.source_map c.target_map) ∘ τ)
      ((table J).upper U c d m))
      (((J.reduced hη).associated hτ).value x) ((J.table η).upper U c d m) := by
  have := Polarized.graded_noetherian hF
  obtain ⟨_,_,hz,hb⟩ := Polarized.theorem_8_17 U d ha c k hk hF he R hm (formula J hτ)
  have hl := (Polarized.theorem_8_17 U d ha c k hk hF he R hm (J.formula hη hτ)).2.2.2
  exact quotients J hτ hη _ _ hz hb hl (weak_upper J hτ hη U c ha m) q hq eq f hf ef

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
