import CombUnipotent.Analysis.NativeRallisGrowth
import CombUnipotent.Analysis.OpenCellCompactTenStatement

/-!
# The genuine cokernel in JAMS Theorem 7.12(d)

Use the whole upper sum for compact admissibility. This argument needs no
filtration, orbit rank, or associated-cycle hypotheses on the smaller lifts.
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

include h hπ hb hμ

set_option maxHeartbeats 1700000 in
theorem star_sequence (hc : s = .Cstar) (k : Cases s xs)
    (W : F.Residue (Lower xs)) {L : Sections R} {Y : Sections U}
    (cell : F.IntegralData π J L Y) (gen : Y.Generated)
    {f : (∀ i, F.space i) →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ j, W.space j)}
    (hi : Function.Injective f) (hf : ∀ g x, f (piAct F.action g x) = L.τ g (f x))
    (hs : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (hp : ∀ g x, p (L.τ g x) = W.action g (p x)) :
    ThirdQuotient (piAct (F.output Z)) Y.τ (piAct (fun j ↦ ⇑(W.lifts π j))) := by
  let : ∀ i, UniformSpace (F.OutputSpace Z i) := F.outUniform Z
  let : ∀ i, IsUniformAddGroup (F.OutputSpace Z i) := F.outGroup Z
  let : ∀ i, CompleteSpace (F.OutputSpace Z i) := F.outComplete Z
  let : ∀ i, FirstCountableTopology (F.OutputSpace Z i) :=
    fun i ↦ first_quotient (Z i).I.left.form.ker
  let : ∀ i, ContinuousSMul ℂ (F.OutputSpace Z i) := fun i ↦ by infer_instance
  have := A.right
  obtain ⟨B,D,hB⟩ := cell
  let := B.add
  let := B.mod
  let := B.top
  choose P τ hT hP using fun i ↦ F.integral_test Z i h hπ hb hμ
  have hK := (CompactAverages.sum hT).of_injection B.compact hi hf
  have hm := hK.compare B.compact.toCompactPair R.native.separates hi hf
  have hC := F.closed_target Z h hμ D gen
  have ha (g a : A.G) (x : E) (y : V) :
      coefficients π J g (π a x) y = coefficients π J (g*a) x y := by
    change J (π g (π a x)) y = J (π (g*a) x) y
    rw [map_mul]
    rfl
  have ht (g a : A.G) (w : L.X) : L.τ (F.j g) (L.τ (F.j a) w) = L.τ (F.j (g*a)) w := by
    rw [map_mul,map_mul]
    rfl
  have hsplit := W.splits h (Submodule.zero_mem _) hμ hc k
  have hz := (Presents.sum hP).exact (ρ := W.action ∘ F.j) (τ := W.action ∘ F.ι)
    hB hm hC (fun g ↦ hf (F.j g)) (fun g ↦ hf (F.ι g)) hs ho hk
    (fun g ↦ hp (F.j g)) (fun g ↦ hp (F.ι g)) ha ht (block_commutes hsplit)
  obtain ⟨e,he⟩ := smaller_full π hsplit
  exact hz.change e he

end Family
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
