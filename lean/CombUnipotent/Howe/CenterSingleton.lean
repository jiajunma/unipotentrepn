import CombUnipotent.Howe.ProjectionSingleton

/-!
# Simplicity from a singleton upper cycle and detection

A nonzero object has a simple quotient. Its cycle exhausts the
available coefficient. Detection on the kernel forces that kernel
to vanish. There is no lower bound hypothesis on the integral
action, nor any requirement of unitarity on the full object.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD
variable {G : Type} [Group G] {X : Action G}
    {C : Associated.{0} G} {v : MarkedCycle} {E : ILS}
    (a : ACC (operators X)) (h : C.has (operators X) v) (b : v ≤ MYD.generator E)
    (d : ∀ M, Visible (X := X) C M)

include a h b d

theorem singleton_maximal (N : Invariant (operators X)) (u : MaximalIn (whole (operators X)) N) :
    N.val = ⊥ ∧ v = MYD.generator E := by
  let t := operators X
  let M := whole t
  have := over_closed M N
  have : T2Space (Layer M N) := inferInstanceAs (T2Space (M.val ⧸ over M N))
  let q := mapTo N (ContinuousLinearMap.id ℂ X.V)
  have ho : IsOpenMap q := (over M N).isOpenMap_mkQ.comp (asWhole t).toHomeomorph.isOpenMap
  have hs : Function.Surjective q := (over M N).mkQ_surjective.comp (asWhole t).surjective
  have e : ∀ g x, q (t g x) = onLayer M N g (q x) := fun _ _ ↦ rfl
  obtain ⟨r,w,hr,hw,eq⟩ := C.exact h q ho hs e
  have le : w ≤ v := eq.symm ▸ le_add_of_nonneg_left (C.effective hr)
  have ew := singleton_squeeze (C.effective hw) (le.trans b) (d M N u w hw)
  have ev := le_antisymm b (ew ▸ le : MYD.generator E ≤ v)
  have k : q.ker = ⊥ :=
    zero_of_invisible a (d (kernel e)) (Associated.kernel_null h ((ew.trans ev.symm) ▸ hw) ho hs e)
  refine ⟨eq_bot_iff.mpr ?_,ev⟩
  intro x hx
  have hx' : x ∈ q.ker := (mapTo_zero (q := ContinuousLinearMap.id ℂ X.V) N x).mpr hx
  exact k ▸ hx'

theorem singleton_simple (n : Nontrivial X.V) :
    X.Simple ∧ C.has (operators X) (MYD.generator E) := by
  obtain ⟨N,u⟩ := maximal_exists a
  have e := singleton_maximal a h b d N u
  refine ⟨⟨n,?_⟩,e.2 ▸ h⟩
  intro W hc hw
  by_cases ht : W = ⊤
  · exact .inr ht
  let T : Invariant (operators X) := ⟨W,hc,hw⟩
  obtain ⟨R,le,hr⟩ := maximal_in a (proper_iff.mpr (show T.val ≠ ⊤ from ht))
  exact .inl (eq_bot_iff.mpr ((show W ≤ R.val from le).trans
    (singleton_maximal a h b d R hr).1.le))

end BMSZ.Theory.Paper.Howe
