import CombUnipotent.Howe.TraceCentral
import CombUnipotent.Howe.TraceLeading
import CombUnipotent.Howe.TraceCompact

/-!
# Finite equations on the full smooth representation

In every positive degree there is an actual zero operator presented
by a finite sum of ordered words. The symbol of this presentation
is a positive power of the trace symbol.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open LinearMap Polynomial
open scoped Classical

variable {ι : Type} [Fintype ι]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V}

def traceFunction (R : RootDensity.Signature) (a : Module.Basis ι ℝ (real C))
    (m : ℕ) (ξ : ι → ℂ) : ℂ :=
  traceWords (fun i ↦ (dualAxis R a i).val) ξ m 1

omit [FiniteDimensional ℂ V] in
theorem trace_expansion {A : Type} [Ring A] [Algebra ℂ A]
    (b : ι → Module.End ℂ V) (D : ι → A) (m : ℕ) (Z : Module.End ℂ V) :
    Expansion D m (traceWords b D m Z) (fun η ↦ traceWords b η m Z) := by
  refine ⟨Fin m → ι,inferInstance,fun w ↦ (List.ofFn w).reverse,
    fun w ↦ trace ℂ V (Z * letters b m w),fun w ↦ ?_,?_,fun ξ ↦ ?_⟩ <;>
      simp [traceWords,list_letters]

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {S : ClassicalGroup} {d : S.CoverData}
  {π : S.G →* (E →L[ℂ] E)} (a : Module.Basis ι ℝ (real S.space))

theorem trace_equation [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
    (h : CasselmanWallach d π) (w : WeakAction (S := S) π) {m : ℕ} (hm : 0 < m) :
    ∃ r : ℕ, 0 < r ∧ Expansion (fun i ↦ Theta.derived d w (a i)) (m*r) 0
      ((traceFunction S.sig a m)^r) := by
  obtain ⟨p,hp,hr,hz⟩ := trace_central_polynomial a h w m
  refine ⟨p.natDegree,hr,?_⟩
  rw [← hz]
  exact (trace_expansion (fun i ↦ (dualAxis S.sig a i).val)
    (fun i ↦ Theta.derived d w (a i)) m 1).monic hm hp

theorem equation_contract {r : ℕ → ℕ}
    {c : ℂ} (hc : c ≠ 0) {ξ : ι → ℝ}
    (h : ∀ m : ℕ, 0 < m → m ≤ Module.finrank ℂ S.V →
      (traceFunction S.sig a m ^ r m) (fun i ↦ c * ξ i) = 0) :
    (0 : ι → ℝ) ∈ closure (Set.range fun g : S.G ↦ coaction a g ξ) := by
  apply contract_covector a hc
  intro m hm hb
  have he := h m hm hb
  rw [Pi.pow_apply] at he
  exact by_contra fun e ↦ pow_ne_zero (r m) e he

end BMSZ.Howe.Scale
