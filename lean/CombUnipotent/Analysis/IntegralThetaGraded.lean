import CombUnipotent.Analysis.IntegralThetaCompact

/-! # Theorem 8.17 from the graded map and the calculation on reduced modules -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module TensorProduct
open scoped Classical TensorProduct

universe u
variable {K L H G D E V W : Type*} [Group K] [Group L] [Group H] [Group G]
  [Fintype D] [Fintype E] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y A : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [CommRing A] [Algebra (Poly V) A] [Algebra (Poly W) A]
  [SMulCommClass (Poly V) (Poly W) A]
  {F : Layers V X} {P : Paths V H D} {i : K →* H} {r : H → X →L[ℂ] X}
  {T : Layers W Y} {Q : Paths W G E} {j : L →* G} {s : G → Y →L[ℂ] Y}
  {B C : Type*} [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B]
  [AddCommGroup C] [PartialOrder C] [IsOrderedAddMonoid C]
  {a : K → A → A} {b : TargetMove (Poly V) (Poly W) L a}
  {I : Ideal (Poly V)} {J : Ideal (Poly W)} {m : ℕ}
  {U : Associated.{u} (Poly V) K B} {Z : Associated.{u} (Poly W) L C}
  {θ : B →+ C}
  {κ : K → Coordinate V → Coordinate V}

theorem theorem_8_17 (hF : Layers.Good P i r F) (hT : Layers.Good Q j s T)
    (f : Theta (Poly V) (Poly W) a hF.compact →ₗ[Poly W] T.Gr)
    (hf : Function.Surjective f)
    (he : ∀ l z, f (b.action hF.compact l z) = hT.compact l (f z))
    (hd : ∀ k a x, r (i k) (F.act a x) = F.act (κ k a) (r (i k) x))
    (hi : ∀ k p, p ∈ I → MvPolynomial.rename (κ k) p ∈ I)
    (hu : U.valid hF.compact) (hm : power F.Gr I m = ⊥)
    (hJ : J.map (algebraMap (Poly W) A) ≤ (I.map (algebraMap (Poly V) A)).radical)
    (hfg : (J.map (algebraMap (Poly W) A)).FG)
    (ht : (∃ n, power T.Gr J n = ⊥) → Z.valid hT.compact)
    (hr : Reduced U Z θ b I) :
    (∃ n, power T.Gr J n = ⊥) ∧ Z.value hT.compact ≤ θ (U.value hF.compact) := by
  obtain ⟨l,hl⟩ := Transport.of_radical hJ hfg
  have e : b.Pairs (f.comp (diagonal (Poly V) (Poly W) a hF.compact).mkQ) hT.compact :=
    fun l x y ↦ (he l ((diagonal (Poly V) (Poly W) a hF.compact).mkQ (x ⊗ₜ[Poly V] y))).symm
  obtain ⟨hn,hv⟩ := (ThetaQuotient.of_map hf).bounded_upper e
    (hF.preserves hd hi) hu hm hl ht hr
  exact ⟨⟨_,hn⟩,hv⟩

end BMSZ.Analysis.SectionTen.Moment
