import CombUnipotent.Analysis.IntegralPolarUpper
import CombUnipotent.Analysis.IntegralFockBound

/-! # Theorem 8.17 with the explicit geometric upper bound on the target representatives -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

universe w v
variable {V W G H : Type*} {ι : Type w} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)



open BMSZ.Orbit

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  {X : Type w} {K L D J : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [Group K] [Group L] [Fintype D] {F : Layers V X} {Y : Paths V L D}
  {i : K →* L} {r : L → X →L[ℂ] X} {D₀ : Fock.Joint F ι J K}
  {u : G → F.Gr →+ F.Gr} (d : Compatible s u)
  {B C : Type*} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]
  [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {A : Associated.{w} (Poly V) G B} {Z : Associated.{w} (Poly W) H C}
  {θ : B →+ C} {xs : DualPart} {m : ℕ} {T : OrbitTable.{w,v} t xs C}


include U d

theorem theorem_8_17 (ha : d.Algebraic) (c : Polarized P Q xs α β)
    (j : K → G) (hj : ∀ g ∈ Q.compactGroup, ∃ k, s.rep (j k) = g)
    (hF : Layers.Good Y i r F) (he : ∀ k, u (j k) = hF.compact k)
    (R : Fock.Representation hF D₀ (b.along j))
    (hm : power F.Gr (input Q xs) m = ⊥) (e : T.Formula Z) :
    Module.Finite (Poly W) (R.layers α β c.target_map).Gr ∧
    (∃ n, power (R.layers α β c.target_map).Gr (output P xs) n = ⊥) ∧
    Z.valid (R.action α β c.source_map c.target_map) ∧
      Z.value (R.action α β c.source_map c.target_map) ≤ T.upper U c d m := by
  have := graded_noetherian hF
  obtain ⟨_,_,_,_,_,f,ho,hl⟩ := U.lemma_8_4 d ha
    ⟨c.dual,c.polarized,LinearMap.ker_eq_bot.mp c.injective,c.adj⟩
    c.source_map c.target_map j hj hF he R
  exact quotient_upper U c ha e hm f ho hl

omit [IsOrderedAddMonoid B] in
theorem theorem_8_17_cycle (ha : d.Algebraic) (c : Polarized P Q xs α β)
    (j : K → G) (hj : ∀ g ∈ Q.compactGroup, ∃ k, s.rep (j k) = g)
    (hF : Layers.Good Y i r F) (he : ∀ k, u (j k) = hF.compact k)
    (R : Fock.Representation hF D₀ (b.along j))
    (hm : power F.Gr (input Q xs) m = ⊥) (e : T.Formula Z) (hu : A.valid u)
    (h : ∀ n < m, T.lift U c (d.layer (preserves d xs) n) =
      θ (A.value ((preserves d xs).action n))) :
    (∃ n, power (R.layers α β c.target_map).Gr (output P xs) n = ⊥) ∧
      Z.value (R.action α β c.source_map c.target_map) ≤ θ (A.value u) := by
  obtain ⟨_,hb,_,h'⟩ := theorem_8_17 U d ha c j hj hF he R hm e
  exact ⟨hb,h'.trans_eq (upper_eq U c T d hm hu h)⟩

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
