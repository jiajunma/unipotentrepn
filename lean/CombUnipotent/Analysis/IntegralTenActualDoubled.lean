import CombUnipotent.Analysis.IntegralTenActualPresentation

/-! # Pointwise and integrated comparison with the actual doubling coefficient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical ComplexConjugate
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology
open BMSZ.Analysis.Positive RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial Symplectic.Two ActualMargins Heisenberg.TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

namespace ClassicalGroup.Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]

variable (F : Family A U R s xs q)
open Moment.Cycle.Stabilizer.FamilyBounds
variable (k : Cases s xs) (x : E) (y : Model (F.l k)) (w : Model (F.m k))
  (u : V) (y' : Model (F.l k)) (w' : Model (F.m k))
variable (Z : (F.d k).Integrals (F.γ k) π J μ)
  (X : Product (F.l k) (F.m k) ≃L[ℂ] Model (F.n k))
  (P : Pairing (F.space k) (Z.I.target.Right 1))

def ambient_kernel (g : A.G) : ℂ :=
  J (π g x) u * P (F.action k (F.j g)
    ((relations (Symplectic.source (F.d k).ambient)).mkQ (X (pureTensor y w))))
      (Z.I.target.projDual 1 (pureTensor y' w'))

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] [IsTopologicalAddGroup V]

theorem ambient_eq (ht : AmbientTests F)
    (hp : ∀ g a b, P (F.action k (F.j g)
      ((relations (Symplectic.source (F.d k).ambient)).mkQ (X a))) (Z.I.target.projDual 1 b) =
        (F.γ k).val g * Z.I.target.form g a b)
    (g : A.G) :
    F.ambient_kernel k x y w u y' w' Z X P g =
      ∫ h, F.two_kernel k π J x y w u y' w' (h,g) ∂(F.S k).dg := by
  rw [ambient_kernel,hp,character_at F k ht]
  change _ * (_ * (Z.I.target.step g).form (pureTensor y w) (pureTensor y' w')) = _
  rw [(Z.I.target.step g).formula,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun h ↦ by
    change J (π g x) u * (choice A k.val.2 g *
      ((F.d k).first.coeff (h,g) y y' * (F.d k).second.coeff (1,h) w w')) =
      choice A k.val.2 g * J (π g x) u * (F.d k).first.coeff (h,g) y y' *
        (F.d k).second.coeff (1,h) w w'
    ring

theorem ambient_value (ht : AmbientTests F)
    (hp : ∀ g a b, P (F.action k (F.j g)
      ((relations (Symplectic.source (F.d k).ambient)).mkQ (X a))) (Z.I.target.projDual 1 b) =
        (F.γ k).val g * Z.I.target.form g a b) :
    Integrable (F.ambient_kernel k x y w u y' w' Z X P) A.dg ∧
      (∫ g, F.ambient_kernel k x y w u y' w' Z X P g ∂A.dg) =
        Z.Ω.form (triple x y w) (triple u y' w') := by
  have := A.σfinite
  have := (F.S k).σfinite
  have he := F.ambient_eq k x y w u y' w' Z X P ht hp
  rw [funext he]
  obtain ⟨h,_,_,_,hZ,_⟩ := F.double_signed k x y w u y' w' Z ht
  exact ⟨h.integral_prod_right, (integral_prod_symm _ h).symm.trans hZ.symm⟩

end ClassicalGroup.Family

namespace ClassicalGroup.Family
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
variable [ContinuousSMul ℂ E]

variable (F : Family A U R s xs q)
open Moment.Cycle.Stabilizer.FamilyBounds
variable (k : Cases s xs) (Z : (F.d k).Integrals (F.γ k) π J μ)
omit [PolynormableSpace ℂ E] [FirstCountableTopology E]

/-- One test on the full trivial lift gives the actual second integral
quotient and the prescribed coefficient at every source element. -/
def Doubled : Prop :=
  ∃ (X : Product (F.l k) (F.m k) ≃L[ℂ] Model (F.n k))
    (P : Pairing (F.space k) (Z.I.target.Right 1))
    (τ : R.G → Z.I.target.Right 1 →L[ℂ] Z.I.target.Right 1),
    Splits X (F.d k).ambient (F.d k).first (F.d k).second F.j F.ι ∧
    CompactAverages R.dk R.native.K.subtype (F.action k) τ P ∧
    Presents A.dg (coefficients π J) P
      (F.action k ∘ F.j) (F.action k ∘ F.ι)
      (weighted (choice U k.val.2) ((Symplectic.target (F.d k).second).onQuotient Z.I.left)) ∧
    ∀ x y w u y' w',
      (∀ g, F.ambient_kernel k x y w u y' w' Z X P g =
        ∫ h, F.two_kernel k π J x y w u y' w' (h,g) ∂(F.S k).dg) ∧
      Integrable (F.ambient_kernel k x y w u y' w' Z X P) A.dg ∧
      (∫ g, F.ambient_kernel k x y w u y' w' Z X P g ∂A.dg) =
        Z.Ω.form (triple x y w) (triple u y' w')

theorem Outputs.doubled {F : Family A U R s xs q} (p : F.Outputs π J μ v)
    (h : Setup s xs q) (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (ht : AmbientTests F) (k : Cases s xs) (Z : (F.d k).Integrals (F.γ k) π J μ) :
    F.Doubled k Z := by
  have he : (F.χ k).val.comp F.ι = choice U k.val.2 :=
    MonoidHom.ext (output_test F ht k)
  refine Exists.elim (p.present h hv k Z) ?_
  intro X hX
  refine Exists.elim hX.2 ?_
  intro P hP
  refine Exists.elim hP ?_
  intro τ hτ
  refine ⟨X,P,τ,hX.1,hτ.1,?_,fun x y w u y' w' ↦ ?_⟩
  · rw [← he]
    exact hτ.2.1
  exact ⟨F.ambient_eq k x y w u y' w' Z X P ht hτ.2.2,
    F.ambient_value k x y w u y' w' Z X P ht hτ.2.2⟩

end ClassicalGroup.Family

end BMSZ.Analysis.SectionTen.InductionStep
