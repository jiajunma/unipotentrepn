import CombUnipotent.AC.Full

/-! # The unique degreewise comparison for any good filtration

The source is finite over the polynomial ring after passing to symbols.
The target carries the induced actions on the full algebraic quotient. The
specification determines the comparison even if the quotient is zero.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  (Z : Model s t α β b)

/-- The uniform version of JAMS 8.4 with a uniqueness specification. -/
def WeightedComparison : Prop :=
  Sheet s →
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X)
    (F : Layers V X) (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u)),
    let B := (Z.presentation M ha).raising Z.onto Z.tgt
    B.layers.space = level F (Z.q M) ∧
    (∀ v, B.layers.act v = Z.D M (HC.direction P v)) ∧
    ∃ hT : Good B.layers (Z.K M),
      ∃! f : Theta (Poly V) (Poly W) a hF.graded →ₗ[Poly W] B.layers.Gr,
        Function.Surjective f ∧
        (∀ h z, f (b.action hF.graded h z) = hT.graded h (f z)) ∧
        ∀ d m (p : Slot ι d) (x : F.space m),
          f ((diagonal (Poly V) (Poly W) a hF.graded).mkQ (p.val ⊗ₜ[Poly V] F.term m x)) =
            B.layers.term (d/2+m) (B.pure p x)

omit [Group H] [Group G] [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    [IsScalarTower ℂ (Poly V) (Pol ι)] [IsScalarTower ℂ (Poly W) (Pol ι)]
    [SMulCommClass (Poly V) ℂ (Pol ι)] [Fintype ι] in
/-- Pure terms, of both polynomial parities, test equality on the source. -/
theorem theta_ext {F : Layers V X} {u : G → F.Gr →+ F.Gr}
    {Y : Type*} [AddCommGroup Y] [Module (Poly W) Y]
    {f g : Theta (Poly V) (Poly W) a u →ₗ[Poly W] Y}
    (h : ∀ d m (p : Slot ι d) (x : F.space m),
      f ((diagonal (Poly V) (Poly W) a u).mkQ (p.val ⊗ₜ[Poly V] F.term m x)) =
      g ((diagonal (Poly V) (Poly W) a u).mkQ (p.val ⊗ₜ[Poly V] F.term m x))) :
    f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := (diagonal (Poly V) (Poly W) a u).mkQ_surjective z
  induction w using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add,map_add,map_add,hv,hw]
  | tmul p z =>
    rw [← decompose p,TensorProduct.sum_tmul,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    induction z using by_terms with
    | hz => simp
    | ha x y hx hy => rw [TensorProduct.tmul_add,map_add,map_add,map_add,hx,hy]
    | ht m x => exact h d m (part d p) x

theorem Model.weighted_comparison : WeightedComparison Z := by
  intro hs X _ _ M F hF ha
  obtain ⟨hT,hf,he,hp⟩ := Z.lift_good M hs hF ha
  refine ⟨rfl,fun _ ↦ rfl,hT,_,⟨hf,he,hp⟩,?_⟩
  rintro f ⟨_,_,hg⟩
  exact theta_ext (F := F) fun d m p x ↦ (hg d m p x).trans (hp d m p x).symm

end BMSZ.AC
