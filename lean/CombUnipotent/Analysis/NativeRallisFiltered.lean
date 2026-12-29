import CombUnipotent.Analysis.NativeRallisRanked

/-!
# The closure of the upper image in the smaller row comparison

A filtered weak assignment compares the compact finite vectors on this
closure. The upper map is injective and the smaller full lifts map onto
the Hausdorff cokernel of its closure.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv


open BMSZ.Analysis.SectionTen.Moment
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E]

namespace Family
open TensorIdentification

variable (F : Family A U R s xs q) (Z : F.Iterates π J μ)
variable (h : Setup s xs q)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

set_option maxHeartbeats 650000 in
include h hμ in
omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ E] in
theorem closure_of_averages (hc : s = .Cstar) (k : Cases s xs)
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
    {O : Type} [Fintype O] {r : Paths U.V U.G O}
    {u : OrbitRanks U.V (doubledOrbit s xs (q.1+q.2))}
    (hA : F.W.Filtered r U.native.K.subtype u)
    {α β : SYD.Cycle} (hx : F.W.has t α) (hy : F.W.has Y.τ β) :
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
  obtain ⟨d,hd,he,m,hm',hq⟩ := hP.exact_closure (ρ := W.action ∘ F.j)
    (τ := W.action ∘ F.ι) hB hm (fun g ↦ hf (F.j g)) (fun g ↦ hf (F.ι g)) hs ho hk
    (fun g ↦ hp (F.j g)) (fun g ↦ hp (F.ι g)) ha ht (block_commutes hsplit)
    (Y.principal D).compact hc hA hx hy
  obtain ⟨e,he'⟩ := smaller_full π hsplit
  exact ⟨d,hd,he,m,hm',hq.change e he'⟩

set_option maxHeartbeats 650000 in
include h hπ hb hμ in
theorem star_closure (hc : s = .Cstar) (k : Cases s xs)
    (W : F.Residue (Lower xs)) {L : Sections R} {Y : Sections U}
    (cell : F.IntegralData π J L Y)
    {f : (∀ i, F.space i) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ j, W.space j)}
    (hi : Function.Injective f) (hf : ∀ g x, f (piAct F.action g x) = L.τ g (f x))
    (hs : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g x, p (L.τ g x) = W.action g (p x))
    {O : Type} [Fintype O] {r : Paths U.V U.G O}
    {u : OrbitRanks U.V (doubledOrbit s xs (q.1+q.2))}
    (hA : F.W.Filtered r U.native.K.subtype u)
    {α β : SYD.Cycle} (hx : F.W.has (piAct (F.output Z)) α) (hy : F.W.has Y.τ β) :
    ∃ d : (∀ i, F.OutputSpace Z i) →L[ℂ] Y.X,
      Function.Injective d ∧ (∀ g x, d (piAct (F.output Z) g x) = Y.τ g (d x)) ∧
      ∃ m : ∀ g y, y ∈ d.range.topologicalClosure → Y.τ g y ∈ d.range.topologicalClosure,
        F.W.has (restricted Y.τ d.range.topologicalClosure m) α ∧
        ThirdQuotient (restricted Y.τ d.range.topologicalClosure m) Y.τ
          (piAct (fun j ↦ ⇑(W.lifts π j))) := by
  let : ∀ i, UniformSpace (F.OutputSpace Z i) := F.outUniform Z
  let : ∀ i, IsUniformAddGroup (F.OutputSpace Z i) := F.outGroup Z
  let : ∀ i, CompleteSpace (F.OutputSpace Z i) := F.outComplete Z
  let : ∀ i, FirstCountableTopology (F.OutputSpace Z i) :=
    fun i ↦ first_quotient (Z i).I.left.form.ker
  let : ∀ i, PolynormableSpace ℂ (F.OutputSpace Z i) :=
    fun i ↦ polynormable_quotient (Z i).I.left.form.ker
  choose P τ hT hP using fun i ↦ F.integral_test Z i h hπ hb hμ
  exact F.closure_of_averages h hμ hc k W cell (f := f) (p := p) hi hf hs ho hk hp
    (X := ∀ i, F.OutputSpace Z i) (t := piAct (F.output Z))
    (CompactAverages.sum hT) (Presents.sum hP)
    (fun x ↦ continuous_pi fun i ↦ F.output_strong Z i (x i)) hA hx hy

end Family
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
