import CombUnipotent.LeviExtension.ClosureActual
import CombUnipotent.LeviExtension.FactorClosure
import CombUnipotent.Analysis.NativeRallisFiltered

/-! # Passing the upper reading through compact averaging -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open OscillatorChoice.Rallis Family Family.SiegelFactors Directional
open Moment.Cycle.Stabilizer.FamilyBounds
open ClassicalGroup.RallisRange

open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E]
variable (F : Family A U R s xs q) (Z : F.Iterates π J μ)
variable (h : Setup s xs q)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)


open TensorIdentification

set_option maxHeartbeats 650000 in
include h hμ in
omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ E] in
/-- The closed upper image inherits the weak reading of the measured
action on the iterated quotients. The smaller full lifts map onto
the cokernel even if the middle term has no weak reading. -/
theorem closure_from_averages (hc : s = .Cstar) (k : Cases s xs)
    (W : F.Residue (Lower xs)) {L : Sections R} {Y : Sections U}
    (cell : F.IntegralData π J L Y)
    {f : (∀ i, F.space i) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ j, W.space j)}
    (hi : Function.Injective f) (hf : ∀ g x, f (piAct F.action g x) = L.τ g (f x))
    (hs : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g x, p (L.τ g x) = W.action g (p x))
    {X D : Type}
    [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [FirstCountableTopology X] [CompleteSpace X] [PolynormableSpace ℂ X]
    [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
    {t : U.G → X →L[ℂ] X} {τ : R.G → D →L[ℂ] D}
    {b : Pairing (∀ i, F.space i) D}
    (hT : CompactAverages R.dk R.native.K.subtype (piAct F.action) τ b)
    (hP : Presents A.dg (coefficients π J) b (piAct F.action ∘ F.j) (piAct F.action ∘ F.ι) t)
    (htc : ∀ x, Continuous fun g ↦ t g x)
    (D₀ : U.CoverData) (hr : ∀ y, Continuous fun g ↦ Y.τ g y)
    (b₀ : Differential (U.native.paths D₀.finite) Y.τ)
    {α : SYD.Cycle} (hx : F.W.has t α)
    (hW : F.W = Weak.actual D₀ (doubledOrbit s xs (q.1+q.2))) :
    ∃ d : X →L[ℂ] Y.X,
      Function.Injective d ∧ (∀ g x, d (t g x) = Y.τ g (d x)) ∧
      ∃ m : ∀ g y, y ∈ d.range.topologicalClosure → Y.τ g y ∈ d.range.topologicalClosure,
        F.W.has (restricted Y.τ d.range.topologicalClosure m) α ∧
        ThirdQuotient (restricted Y.τ d.range.topologicalClosure m) Y.τ
          (piAct (fun j ↦ ⇑(W.lifts π j))) := by
  have := A.right
  obtain ⟨B,D,hB⟩ := cell
  let := B.add
  let := B.mod
  let := B.top
  have hK := hT.of_injection B.compact hi hf
  have hm := hK.compare B.compact.toCompactPair R.native.separates hi hf
  have ha (g a : A.G) (x : E) (y : V) :
      coefficients π J g (π a x) y = coefficients π J (g*a) x y := by
    change J (π g (π a x)) y = J (π (g*a) x) y
    rw [map_mul]
    rfl
  have ht (g a : A.G) (w : L.X) : L.τ (F.j g) (L.τ (F.j a) w) = L.τ (F.j (g*a)) w := by
    rw [map_mul,map_mul]
    rfl
  have hsplit := W.splits h (Submodule.zero_mem _) hμ hc k
  have hcont : Continuous fun k ↦ (U.native.K.subtype k)⁻¹ :=
    continuous_subtypeVal.inv
  have hc : Accepts U.dk (fun k ↦ (U.native.K.subtype k)⁻¹) t
      {κ | Continuous κ} :=
    accepts_compact fun x ↦ (htc x).comp hcont
  have hcl := fun {d : X →L[ℂ] Y.X} (hi : Function.Injective d)
      (he : ∀ g x, d (t g x) = Y.τ g (d x)) ↦
    closure_actual D₀ _ (hW ▸ hx) hr b₀ (Y.principal D).compact hc hi he
  obtain ⟨d,hd,he,m,hm',hq⟩ := factor_closure (L := Weak.actual D₀ (doubledOrbit s xs (q.1+q.2)))
    (α := α) (ρ := W.action ∘ F.j)
    (τ := W.action ∘ F.ι) hP hB hm (fun g ↦ hf (F.j g)) (fun g ↦ hf (F.ι g)) hs ho hk
    (fun g ↦ hp (F.j g)) (fun g ↦ hp (F.ι g)) ha ht (block_commutes hsplit)
    hcl
  obtain ⟨e,he'⟩ := smaller_full π hsplit
  exact ⟨d,hd,he,m,by rw [hW]; exact hm',hq.change e he'⟩

end BMSZ.Theory.LeviExtension
