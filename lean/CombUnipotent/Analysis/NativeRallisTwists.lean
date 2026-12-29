import CombUnipotent.Analysis.NativeRallisIterates

/-!
# The two restrictions of the determinant

At every signature the same flag determines the twist before the first
integral and the twist after the second. The integral formula uses the
pairing on the entire full scalar quotient.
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
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E]
open Moment.Cycle.Stabilizer.FamilyBounds

namespace Family
variable (F : Family A U R s xs q) (Z : F.Iterates π J μ) (i : Cases s xs)

/-- For the switched term of 7.12(b) these are exactly the two determinants.
The formulas also record that neither twist occurs in the unswitched term. -/
theorem both_characters (ht : AmbientTests F) :
    (F.γ i).val = choice A i.val.2 ∧
      (F.χ i).val.comp F.ι = choice U i.val.2 :=
  ⟨character_at F i ht,MonoidHom.ext (output_test F ht i)⟩

omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem output_formula (ht : AmbientTests F) :
    F.output Z i = weighted (choice U i.val.2)
      ((Symplectic.target (F.d i).second).onQuotient (Z i).I.left) :=
  congrArg (fun c ↦ weighted c ((Symplectic.target (F.d i).second).onQuotient (Z i).I.left))
    (F.both_characters i ht).2

variable (h : Setup s xs q)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

include h hπ hb hμ

set_option maxHeartbeats 600000 in
theorem signed_integral (ht : AmbientTests F) : F.Doubled i (Z i) := by
  obtain ⟨X,hX,P,τ,ha,hp,hg⟩ := F.integral_trace Z i h hπ hb hμ
  refine ⟨X,P,τ,hX,ha,?_,fun x y w u y' w' ↦ ?_⟩
  · rw [← (F.both_characters i ht).2]
    exact hp
  exact ⟨F.ambient_eq i x y w u y' w' (Z i) X P ht hg,
    F.ambient_value i x y w u y' w' (Z i) X P ht hg⟩

end Family
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
