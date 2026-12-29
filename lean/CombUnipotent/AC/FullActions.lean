import CombUnipotent.AC.ChartScalars
import CombUnipotent.AC.Interchange
import CombUnipotent.Analysis.IntegralFockGenerators

/-! # The two vacuum actions on the entire joint polarization -/

noncomputable section

namespace BMSZ.AC
open Module BMSZ.Orbit BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.Moment.Fock
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  (C : Chart P Q α β) (ho : LinearMap.range β = P.polarization Q)

open MvPolynomial
namespace FullChart

def change {u : W ≃ₗ[ℂ] W} {v : V ≃ₗ[ℂ] V} (hu : u ∈ P.complexK) (hv : v ∈ Q.complexK) :
    Module.End ℂ (ι → ℂ) :=
  (substitution C ho hu hv).exists.choose

omit [Fintype ι] [FiniteDimensional ℂ V] [Algebra (Poly V) (Pol ι)]
    [Algebra (Poly W) (Pol ι)] in
theorem change_apply {u : W ≃ₗ[ℂ] W} {v : V ≃ₗ[ℂ] V} (hu : u ∈ P.complexK)
    (hv : v ∈ Q.complexK) (z : ι → ℂ) :
    β (change C ho hu hv z) = howeAction (u,v) (β z) :=
  (substitution C ho hu hv).exists.choose_spec z

def source (s : Cover G Q) (g : G) : Pol ι → Pol ι :=
  Native.twist (change C ho P.complexK.one_mem (s.compact g⁻¹)) (s.vacuum g)

def target (t : Cover H P) (k : H) : Pol ι → Pol ι :=
  Native.twist (change C ho (t.compact k⁻¹) Q.complexK.one_mem) (t.vacuum k)

theorem commute (k : H) (g : G) (p : Pol ι) :
    target C ho t k (source C ho s g p) = source C ho s g (target C ho t k p) :=
  interchange C (change_apply C ho P.complexK.one_mem (s.compact g⁻¹))
    (change_apply C ho (t.compact k⁻¹) Q.complexK.one_mem)
    (Native.pull_twist _ _) (Native.pull_twist _ _) p

variable (hs : algebraMap (Poly V) (Pol ι) = pullback α β)
  (ht : algebraMap (Poly W) (Pol ι) = pullback β α)

/-- Both actions use the vacuum itself, including its value on the deck element. -/
def action (hs : algebraMap (Poly V) (Pol ι) = pullback α β)
    (ht : algebraMap (Poly W) (Pol ι) = pullback β α) (s : Cover G Q) (t : Cover H P) :
    TargetMove (Poly V) (Poly W) H (source C ho s) where
  move k :=
    { toFun := target C ho t k
      map_add' x y := by
        have h : Pull (target C ho t k) (change C ho (t.compact k⁻¹) Q.complexK.one_mem)
            (t.vacuum k) := Native.pull_twist _ _
        apply MvPolynomial.funext
        intro z
        rw [h,map_add,map_add,h,h,mul_add]
      map_smul' := source_scalars C (t.compact k⁻¹)
        (change_apply C ho (t.compact k⁻¹) Q.complexK.one_mem) (Native.pull_twist _ (t.vacuum k)) hs }
  semi k r := ⟨_,target_scalars C (t.compact k⁻¹)
    (change_apply C ho (t.compact k⁻¹) Q.complexK.one_mem) (Native.pull_twist _ (t.vacuum k)) ht r⟩
  commute := commute (s := s) (t := t) C ho

theorem actions (s : Cover G Q) (t : Cover H P) :
    PolynomialActions s t β (source C ho s) (action C ho hs ht s t) :=
  ⟨fun g ↦ ⟨_,change_apply C ho P.complexK.one_mem (s.compact g⁻¹),Native.pull_twist _ _⟩,
   fun k ↦ ⟨_,change_apply C ho (t.compact k⁻¹) Q.complexK.one_mem,Native.pull_twist _ _⟩⟩

/-- In particular, when a regular descent is given, its two substitutions
agree with these on every polynomial. -/
theorem unique_actions {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
    (h : PolynomialActions s t β a b) :
    (∀ g, a g = source C ho s g) ∧ (∀ k, ⇑(b.move k) = target C ho t k) := by
  constructor
  · intro g
    obtain ⟨q,hq,hp⟩ := h.source g
    exact pull_unique C hq (change_apply C ho P.complexK.one_mem (s.compact g⁻¹))
      hp (Native.pull_twist _ _)
  · intro k
    obtain ⟨q,hq,hp⟩ := h.target k
    exact pull_unique C hq (change_apply C ho (t.compact k⁻¹) Q.complexK.one_mem)
      hp (Native.pull_twist _ _)

/-- Construct the chart, compact actions and oscillator before taking any quotient. -/
def model (hs : algebraMap (Poly V) (Pol ι) = pullback α β)
    (ht : algebraMap (Poly W) (Pol ι) = pullback β α) (s : Cover G Q) (t : Cover H P) :
    Model s t α β (action C ho hs ht s t) :=
  ⟨C,ho,hs,ht,actions C ho hs ht s t,(Oscillator.exists_oscillator C).some⟩

end FullChart

end BMSZ.AC
