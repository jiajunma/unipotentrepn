import CombUnipotent.Howe.AlgebraicImage

/-!
# The relation on the algebraic targets and proportionality of maps
-/

noncomputable section
namespace BMSZ.AC.Model.AlgebraicJoint
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable {Z : Model s t α β b} {M : HC s X} {N : HC t Y} {T : HC t Z'}
  (f : Z.AlgebraicJoint M N) (g : Z.AlgebraicJoint M T)

theorem paired_mem (p : Pol ι) (x : X) : (f.val p x,g.val p x) ∈ f.pairedSpan g :=
  Submodule.subset_span ⟨p,x,rfl⟩

theorem target_iso (hc : Z.AlgebraicColumns) (hm : M.Irreducible)
    (hn : N.Irreducible) (ht : T.Irreducible) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ e : Y ≃ₗ[ℂ] Z', N.Respects T e.toLinearMap ∧ ∀ p x, e (f.val p x) = g.val p x := by
  have a : ∀ k, f.pairedSpan g ≤ (f.pairedSpan g).comap ((N.K k).prodMap (T.K k)) := by
    intro k
    apply Submodule.span_le.mpr
    rintro _ ⟨p,x,rfl⟩
    change (N.K k (f.val p x),T.K k (g.val p x)) ∈ f.pairedSpan g
    rw [← f.laws.target,← g.laws.target]
    exact f.paired_mem g _ x
  have d : ∀ A, f.pairedSpan g ≤ (f.pairedSpan g).comap ((N.D A).prodMap (T.D A)) := by
    intro A
    apply Submodule.span_le.mpr
    rintro _ ⟨p,x,rfl⟩
    change (N.D A (f.val p x),T.D A (g.val p x)) ∈ f.pairedSpan g
    rw [← f.laws.targetLie,← g.laws.targetLie]
    exact f.paired_mem g _ x
  obtain ⟨p,x,hx⟩ := f.nonzero_iff.mp hf
  obtain ⟨q,y,hy⟩ := g.nonzero_iff.mp hg
  let R : HC.Relation N T := ⟨f.pairedSpan g,fun k _ _ h ↦ a k h,fun A _ _ h ↦ d A h,
    f.paired_proper g hc hm hf hg,⟨_,_,f.paired_mem g p x,hx⟩,⟨_,_,f.paired_mem g q y,hy⟩⟩
  obtain ⟨e,he,hr⟩ := R.graph hn ht
  exact ⟨e,he,fun p x ↦ hr _ _ (f.paired_mem g p x)⟩

theorem proportional (k : Z.AlgebraicJoint M N) (hc : Z.AlgebraicColumns)
    (hm : M.Irreducible) (hn : N.Irreducible) (hf : f ≠ 0) : ∃ c : ℂ, k = c • f := by
  by_cases hk : k = 0
  · exact ⟨0,hk.trans (zero_smul _ _).symm⟩
  obtain ⟨e,he,h⟩ := f.target_iso k hc hm hn hn hf hk
  obtain ⟨c,hc⟩ := hn.scalar he
  exact ⟨c,Subtype.ext (LinearMap.ext fun p ↦ LinearMap.ext fun x ↦
    (h p x).symm.trans (hc (f.val p x)))⟩

end BMSZ.AC.Model.AlgebraicJoint
