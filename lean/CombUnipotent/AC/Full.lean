import CombUnipotent.AC.Graded
import CombUnipotent.AC.Source
import CombUnipotent.AC.Sheets

/-! # The full algebraic polynomial quotient of JAMS §8.2

The quotient is defined before choosing either filtration. It uses all source
Lie directions, including the compact ones, and the entire complex compact group.
The source module itself is the second tensor factor.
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

/-- Coordinate data for the polynomial realization. The source and target ring
maps are fixed by the bilinear adjoint and the same polarization. -/
structure Model (s : Cover G Q) (t : Cover H P)
    (α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
    (b : TargetMove (Poly V) (Poly W) H a) where
  chart : Chart P Q α β
  onto : LinearMap.range β = P.polarization Q
  src : algebraMap (Poly V) (Pol ι) = pullback α β
  tgt : algebraMap (Poly W) (Pol ι) = pullback β α
  actions : PolynomialActions s t β a b
  oscillator : Oscillator P Q β

namespace Model

variable (Z : Model s t α β b) (M : HC s X)

def omega (Y : Q.g) : Module.End ℂ (Pol ι) := Z.oscillator.derived Z.chart.dual 0 Y.val

def omegaLeft (A : P.g) : Module.End ℂ (Pol ι) := Z.oscillator.derived Z.chart.dual A.val 0

def relations : Submodule ℂ (Pol ι ⊗[ℂ] X) :=
  Submodule.span ℂ {z |
    (∃ Y : Q.g, ∃ p x, Z.omega Y p ⊗ₜ[ℂ] x + p ⊗ₜ[ℂ] M.D Y x = z) ∨
    (∃ g p x, a g p ⊗ₜ[ℂ] M.K g x - p ⊗ₜ[ℂ] x = z)}

abbrev Full := (Pol ι ⊗[ℂ] X) ⧸ Z.relations M

def q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Z.Full M :=
  (TensorProduct.mk ℂ (Pol ι) X).compr₂ (Z.relations M).mkQ

theorem q_apply (p : Pol ι) (x : X) : Z.q M p x = (Z.relations M).mkQ (p ⊗ₜ[ℂ] x) :=
  rfl

theorem spans : Submodule.span ℂ {y | ∃ p x, Z.q M p x = y} = ⊤ := by
  refine eq_top_iff.mpr fun y hy ↦ ?_
  clear hy
  obtain ⟨z,rfl⟩ := (Z.relations M).mkQ_surjective y
  induction z using TensorProduct.inductionOn with
  | tmul p x => exact Submodule.subset_span ⟨p,x,rfl⟩
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

theorem lie_relation (Y : Q.g) (p : Pol ι) (x : X) :
    Z.q M (Z.omega Y p) x + Z.q M p (M.D Y x) = 0 := by
  rw [q_apply,q_apply,← map_add]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (.inl ⟨Y,p,x,rfl⟩))

theorem compact_relation (g : G) (p : Pol ι) (x : X) :
    Z.q M (a g p) (M.K g x) = Z.q M p x := by
  rw [q_apply,q_apply,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (.inr ⟨g,p,x,rfl⟩))

def induced (T : Module.End ℂ (Pol ι)) (h₁ : ∀ Y p, T (Z.omega Y p) = Z.omega Y (T p))
    (h₂ : ∀ g p, T (a g p) = a g (T p)) : Module.End ℂ (Z.Full M) :=
  (Z.relations M).mapQ (Z.relations M) (T.rTensor X) (by
    apply Submodule.span_le.mpr
    rintro _ (⟨Y,p,x,rfl⟩|⟨g,p,x,rfl⟩)
    · rw [SetLike.mem_coe,Submodule.mem_comap,map_add,LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul,h₁]
      exact Submodule.subset_span (.inl ⟨Y,T p,x,rfl⟩)
    rw [SetLike.mem_coe,Submodule.mem_comap,map_sub,LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul,h₂]
    exact Submodule.subset_span (.inr ⟨g,T p,x,rfl⟩))

def D (A : P.g) : Module.End ℂ (Z.Full M) :=
  Z.induced M (Z.omegaLeft A)
    (fun Y p ↦ DFunLike.congr_fun
      (Z.oscillator.derived_commute Z.chart.dual Z.onto (Y := Y.val) A.prop).eq p)
    (fun g p ↦ DFunLike.congr_fun
      (Z.actions.left Z.oscillator Z.chart.dual Z.onto g A.val).eq.symm p)

def K (h : H) : Module.End ℂ (Z.Full M) :=
  Z.induced M (coeffOp (of_pullback α β Z.src) (b.move h))
    (fun Y p ↦ DFunLike.congr_fun
      (Z.actions.right Z.oscillator Z.chart.dual Z.onto
        (of_pullback α β Z.src) h Y.val).eq p)
    (fun g p ↦ b.commute h g p)

theorem presentation {F : Layers V X} (ha : ∀ u, F.act u = M.D (HC.direction Q u)) :
    Presentation Z.oscillator Z.chart F M.K b (Z.q M) (Z.K M)
      (fun v ↦ Z.D M (HC.direction P v)) where
  spans := Z.spans M
  source u p x := by rw [ha]; exact Z.lie_relation M (HC.direction Q u) p x
  target _ _ _ := rfl
  diagonal := Z.compact_relation M
  equiv _ _ _ := rfl

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

/-- A stronger filtered version. Every compatible good source filtration works.
The symbol map is specified on each homogeneous tensor in its actual degree. -/
theorem lift_good (hs : Sheet s) {F : Layers V X} (hF : Good F M.K)
    (ha : ∀ u, F.act u = M.D (HC.direction Q u)) :
    let A := Z.presentation M ha
    let B := A.raising Z.onto Z.tgt
    let f := A.comparison Z.onto Z.src Z.tgt Z.actions hF
    ∃ hT : Good B.layers (Z.K M), Function.Surjective f ∧
      (∀ h z, f (b.action hF.graded h z) = hT.graded h (f z)) ∧
      ∀ d m (p : Slot ι d) (x : F.space m),
        f ((diagonal (Poly V) (Poly W) a hF.graded).mkQ (p.val ⊗ₜ[Poly V] F.term m x)) =
          B.layers.term (d/2+m) (B.pure p x) := by
  let A := Z.presentation M ha
  let B := A.raising Z.onto Z.tgt
  have := hF.fg
  have hf := lemma_8_3 (M.compatible hF ha) Z.actions hs (M.regular hF) Z.chart Z.src Z.tgt
  refine ⟨A.lift_of_finite Z.onto Z.src Z.tgt Z.actions hF hf,
    A.onto Z.onto Z.src Z.tgt Z.actions hF,?_,fun _ _ ↦
      A.formula Z.onto Z.src Z.tgt Z.actions hF⟩
  intro h z
  exact (B.balanced (of_pullback α β Z.src) (A.source_symbol Z.onto Z.src)).equivariant
    (A.invariant Z.onto Z.tgt Z.actions hF)
    (fun h ↦ B.equivariant (b.move h) (Presentation.degree Z.actions h) (Z.K M h) (A.equiv h)) h z

/-- JAMS Lemma 8.4 in the algebraic polynomial realization. The equalities of
actions and of the image filtration identify all the witnesses. -/
theorem lemma_8_4 (hs : Sheet s) (h : M.FiniteLength) :
    ∃ (F : Layers V X) (T : Layers W (Z.Full M)) (hF : Good F M.K) (hT : Good T (Z.K M)),
      (∀ u, F.act u = M.D (HC.direction Q u)) ∧
      (∀ v, T.act v = Z.D M (HC.direction P v)) ∧
      T.space = level F (Z.q M) ∧
      ∃ f : Theta (Poly V) (Poly W) a hF.graded →ₗ[Poly W] T.Gr,
        Function.Surjective f ∧ ∀ g z, f (b.action hF.graded g z) = hT.graded g (f z) := by
  obtain ⟨F,hF,ha⟩ := M.exists_good h
  obtain ⟨hT,hf,he,_⟩ := Z.lift_good M hs hF ha
  exact ⟨F,_,hF,hT,ha,fun _ ↦ rfl,rfl,_,hf,he⟩

end Model
end BMSZ.AC
