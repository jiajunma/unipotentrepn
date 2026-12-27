import CombUnipotent.Analysis.IntegralCycleReflectionNative
import CombUnipotent.Analysis.IntegralTenBuilt

/-! # Passing from the marked induction to the full equality on a constructed row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {G H : Type} [Group G] [Group H] {S A : Stage} {x : ℕ} {xs : DualPart}
  {s : PolarOrbit.Cover G A.space} {t : PolarOrbit.Cover H S.space}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : RootType}
  (B : Program S A)
  (L : Indexed s (source A.space B.orbit))
  (J : Indexed (dualCover t) (orbitRanks S.space B.orbit))
  {ρ : A.native.K → G} (hρ : Covers s ρ)
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (MvPolynomial ι ℂ)] [Algebra (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) (Poly S.V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly A.V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly A.V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly S.V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {bb : TargetMove (Poly A.V) (Poly S.V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  (U : PolynomialActions s t β aa bb) (c : Polarized S.space A.space B.orbit α β)
  {X : Smooth A} {p : Paint (x :: xs)} (T : InductionStep.Theta S X x)
  (fA : (A.native.cover.proj.ker : Set A.G).Finite)
  (fS : (S.native.cover.proj.ker : Set S.G).Finite)
  {τ : S.native.K → H} (hτ : Covers (dualCover t) τ)
  (hK : PolynomialActions.CompactAgreement T.Ω s t S.native.defining.data.rep
    A.native.defining.data.rep A.native.K.subtype S.native.K.subtype ρ τ)
  (hs : p.Realizes S) (hA : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
  (hB : B = p.program hs hA hd) (D : T.RowData hs hA) (prev : Built p.tail X)

theorem line_admits (u : Line X) : Layers.Admits A.dk A.native.K.subtype X.π := by
  refine ⟨inferInstance,inferInstance,inferInstance,?_,?_⟩
  · exact fun x ↦ (X.strong x).comp continuous_subtypeVal.inv
  intro κ _ x
  have ha (g : A.G) : X.π g x = u.character.val g • x := by
    apply u.coord.injective
    rw [u.equivariant,map_smul,smul_eq_mul]
  refine ⟨(∫ k : A.native.K, κ k * u.character.val k.val⁻¹ ∂A.dk) • x,fun l ↦ ?_⟩
  simp_rw [ha,map_smul,smul_eq_mul,← mul_assoc]
  exact (integral_mul_const _ _).symm

theorem built_admits {q : Paint xs} (h : Built q X) :
    Layers.Admits A.dk A.native.K.subtype X.π := by
  cases h with
  | start _ a => exact line_admits a.line
  | step _ _ _ T =>
    exact twist_admits (lift_admits T.Ω T.input) continuous_subtypeVal T.after

include hK hB D prev U c in
theorem ordinary_realized (hk : S.sig.kind = ordinary γ)
    (a : Vacuum s t γ A.space.gradingSignature S.space.gradingSignature η ν)
    (R : Characters.Realization (S := S) (S.native.paths fS)
      ((J.reduced (normal_target a)).associated hτ))
    (h : RealizedPair L hρ (A.native.paths fA) η X) :
    RealizedPair J hτ (S.native.paths fS) ν T.rep := by
  subst B
  obtain ⟨_,hp,r⟩ := prev.induction
  obtain ⟨b⟩ := r.unitary
  obtain ⟨I⟩ := T.integral_exists b hp
  obtain ⟨ha,hs',_,k⟩ := D.large hd
  have he := ordinary_native _ L J hρ U c T fA fS hτ hK (built_admits prev) I
    D.characters hs hA hd rfl hk a h
  exact comparison_pair J hτ (normal_target a) (target_correction a) T D.characters hs hA hd
    (doubles S fS) (fun z ↦ (hK.tgt z).symm) R (D.characters.actions hs hA hd ha hs') k
    hp r (prev.unique r) I he

include hK hB D prev U c in
theorem star_realized (hq : quaternionic S.sig.kind) (a : StarVacuum s t)
    (R : Characters.Realization (S := S) (S.native.paths fS)
      ((J.reduced (star_normals a).2).associated hτ))
    (h : RealizedPair L hρ (A.native.paths fA) 1 X) :
    RealizedPair J hτ (S.native.paths fS) 1 T.rep := by
  subst B
  obtain ⟨_,hp,r⟩ := prev.induction
  obtain ⟨b⟩ := r.unitary
  obtain ⟨I⟩ := T.integral_exists b hp
  obtain ⟨ha,hs',_,k⟩ := D.large hd
  have he := star_native _ L J hρ U c T fA fS hτ hK (built_admits prev) I
    D.characters hs hA hd rfl hq a h
  exact comparison_pair J hτ (star_normals a).2 (target_star_correction a) T D.characters hs hA hd
    (doubles S fS) (fun z ↦ (hK.tgt z).symm) R (D.characters.actions hs hA hd ha hs') k
    hp r (prev.unique r) I he

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
