import CombUnipotent.AC.Filtration
import CombUnipotent.Analysis.IntegralFockLift

/-! # Algebraic image filtrations for JAMS Lemma 8.4

This construction works with the complex compact groups and algebraic modules.
It applies both to the full quotient and to further equivariant quotients.
No topology, irreducibility, stable range, or exactness of a graded functor is used.
-/

noncomputable section

namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X Y G H ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {F : Layers V X} {k : G → Module.End ℂ X}

/-- The good filtration conditions with degree zero empty. The compact directions
preserve the layers. The raising operators are indexed by trace coordinates. -/
structure Good (F : Layers V X) (k : G → Module.End ℂ X) : Prop where
  finite : ∀ n, FiniteDimensional ℂ (F.space n)
  exhaustive : ∀ x, ∃ n, x ∈ F.space n
  stable : ∀ g n x, x ∈ F.space n → k g x ∈ F.space n
  eventual : ∃ N, ∀ n ≥ N, F.space (n+1) = F.nextSpace n

def Good.graded (h : Good F k) (g : G) : F.Gr →+ F.Gr :=
  Fock.move (T := F) (k g) (h.stable g)

theorem Good.fg (h : Good F k) : Module.Finite (Poly V) F.Gr :=
  (F.finite_iff_recurrence h.finite).mpr h.eventual

variable [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y} {l : H → Module.End ℂ Y} {D : Coordinate W → Module.End ℂ Y}

/-- The two ordinary Lie identities and the two compact identities, before grading.
Only the noncompact directions of the full diagonal relation are used here. -/
structure Presentation (R : Oscillator P Q β) (C : Chart P Q α β)
    (F : Layers V X) (k : G → Module.End ℂ X) (b : TargetMove (Poly V) (Poly W) H a)
    (q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y) (l : H → Module.End ℂ Y)
    (D : Coordinate W → Module.End ℂ Y) : Prop where
  spans : Submodule.span ℂ {y | ∃ p x, q p x = y} = ⊤
  source : ∀ u p x, q (R.derived C.dual 0 (traceDirection Q u).val p) x + q p (F.act u x) = 0
  target : ∀ v p x, D v (q p x) = q (R.derived C.dual (traceDirection P v).val 0 p) x
  diagonal : ∀ g p x, q (a g p) (k g x) = q p x
  equiv : ∀ h p x, l h (q p x) = q (b.move h p) x

namespace Presentation

variable {R : Oscillator P Q β} {C : Chart P Q α β}
  (A : Presentation R C F k b q l D)
  (ho : LinearMap.range β = P.polarization Q)
  (hα : algebraMap (Poly V) (Pol ι) = pullback α β)
  (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)

omit [Group G] [Group H] in
include A ho hα in
theorem source_symbol : Source F q := by
  intro u d p m x
  obtain ⟨E,hE⟩ := Oscillator.source C ho hα u
    (R.derived_covariance C.dual ho P.g.zero_mem (traceDirection Q u).prop.1)
  have ht := A.source u p.val x.val
  rw [hE,Tail.op_apply,neg_mul,map_add,map_neg,LinearMap.add_apply,LinearMap.neg_apply] at ht
  have he : q (MvPolynomial.X (R := ℂ) u • p.val) x.val - q p.val (F.act u x.val) =
      q (E.apply p.val) x.val := by
    rw [Algebra.smul_def]
    exact sub_eq_iff_eq_add.mpr (neg_add_eq_zero.mp (by rw [← add_assoc]; exact ht))
  rw [he]
  apply Fock.mem F q _ x
  have := E.degree d p
  omega

/-- The target trace action on the quotient with the half-degree image filtration. -/
def raising (A : Presentation R C F k b q l D)
    (ho : LinearMap.range β = P.polarization Q)
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α) : Raising F q W where
  moment := of_pullback β α hβ
  act := D
  top v d p m x := by
    obtain ⟨E,hE⟩ := Oscillator.target C ho hβ v
      (R.derived_covariance C.dual ho (traceDirection P v).prop.1 Q.g.zero_mem)
    rw [A.target,hE,Tail.op_apply,map_add,LinearMap.add_apply,Algebra.smul_def]
    change q (creation v * p.val) x.val + _ - q (creation v * p.val) x.val ∈ _
    rw [add_sub_cancel_left]
    apply Fock.mem F q _ x
    have := E.degree d p
    omega

variable (U : PolynomialActions s t β a b) (hF : Good F k)

include A ho hβ U hF in
theorem invariant (g : G) (p : Pol ι) (z : F.Gr) :
    (A.raising ho hβ).pair (a g p) (hF.graded g z) = (A.raising ho hβ).pair p z := by
  obtain ⟨_,_,h⟩ := U.source g
  exact (A.raising ho hβ).invariant (a g) (degree_of_pull h) (map_zero (U.linearAction g))
    (U.add g) (k g) (hF.stable g) (fun p _ x ↦ A.diagonal g p x.val) p z

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
include U in
theorem degree (h : H) : Degree (b.move h) := by
  obtain ⟨_,_,he⟩ := U.target h
  exact degree_of_pull he

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)]

/-- The map sends a homogeneous tensor to the class of its image, in the indicated
degree. This formula fixes the map even when the quotient is zero. -/
def comparison (A : Presentation R C F k b q l D)
    (ho : LinearMap.range β = P.polarization Q)
    (hα : algebraMap (Poly V) (Pol ι) = pullback α β)
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)
    (U : PolynomialActions s t β a b) (hF : Good F k) :
    Theta (Poly V) (Poly W) a hF.graded →ₗ[Poly W] (A.raising ho hβ).layers.Gr :=
  ((A.raising ho hβ).balanced (of_pullback α β hα) (A.source_symbol ho hα)).descend
    (A.invariant ho hβ U hF)

theorem formula {d m : ℕ} (p : Slot ι d) (x : F.space m) :
    A.comparison ho hα hβ U hF
      ((Analysis.SectionTen.Moment.diagonal (Poly V) (Poly W) a hF.graded).mkQ
        (p.val ⊗ₜ[Poly V] F.term m x)) =
      (A.raising ho hβ).layers.term (d/2+m) ((A.raising ho hβ).pure p x) :=
  (A.raising ho hβ).pair_term p x

theorem onto : Function.Surjective (A.comparison ho hα hβ U hF) :=
  (A.raising ho hβ).onto (of_pullback α β hα) (A.source_symbol ho hα)
    (A.invariant ho hβ U hF)

include A hF in
omit [Group G] [Group H] [SMulCommClass (Poly V) (Poly W) (Pol ι)] in
theorem exhaustive (y : Y) : ∃ n, y ∈ level F q n := by
  apply Fock.exhaustive F q _ y
  apply eq_top_iff.mpr
  rw [← A.spans]
  apply Submodule.span_mono
  rintro _ ⟨p,x,rfl⟩
  obtain ⟨m,hx⟩ := hF.exhaustive x
  exact ⟨p,m,⟨x,hx⟩,rfl⟩

include A U hF ho hα hβ in
theorem lift_of_finite (hf : Module.Finite (Poly W) (Theta (Poly V) (Poly W) a hF.graded)) :
    Good (A.raising ho hβ).layers l := by
  have hfin := Fock.finite F q hF.finite
  refine ⟨hfin,A.exhaustive hF,fun h ↦ Fock.stable F q _ (degree U h) _ (A.equiv h),?_⟩
  exact ((A.raising ho hβ).layers.finite_iff_recurrence hfin).mp
    (Module.Finite.of_surjective _ (A.onto ho hα hβ U hF))

variable [IsScalarTower ℂ (Poly V) (Pol ι)] [IsScalarTower ℂ (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) ℂ (Pol ι)]

/-- The algebraic lifting step of Lemma 8.4 on the vacuum-compatible part.
The polynomial chart, ordinary actions and source filtration are explicit.
Finiteness follows from Lemma 8.3, including outside the stable range. -/
theorem lift (d : Compatible s hF.graded) (ha : d.Algebraic) :
    ∃ hT : Good (A.raising ho hβ).layers l,
      Function.Surjective (A.comparison ho hα hβ U hF) ∧
      ∀ h z, A.comparison ho hα hβ U hF (b.action hF.graded h z) =
        hT.graded h (A.comparison ho hα hβ U hF z) := by
  have := hF.fg
  refine ⟨A.lift_of_finite ho hα hβ U hF (U.lemma_8_3 d ha C hα hβ),A.onto ho hα hβ U hF,?_⟩
  intro h z
  let B := A.raising ho hβ
  exact (B.balanced (of_pullback α β hα) (A.source_symbol ho hα)).equivariant
    (A.invariant ho hβ U hF)
    (fun h ↦ B.equivariant (b.move h) (degree U h) (l h) (A.equiv h)) h z

end Presentation
end BMSZ.AC
