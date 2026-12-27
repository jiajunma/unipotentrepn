import CombUnipotent.Analysis.IntegralTenResidual

/-! # Reading off the total in Lemma 10.6 from the isomorphisms -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
variable {s : Kind} {xs : DualPart} {q : Signs}
  {D : Type*} {A : WeakAC.{u} D} {b : Signs × Bool → Three} {v : MarkedCycle}

abbrev Cases (s : Kind) (xs : DualPart) := ↥(tests s xs.sum)

def InducedWeak (s : Kind) (xs : DualPart) (q : Signs) (v : MarkedCycle) :=
  inductionMap s.dual (kappa s xs.sum (q.1+q.2)) (forget v)

def Total (s : Kind) (xs : DualPart) (q : Signs) (v : MarkedCycle)
    (b : Signs × Bool → Three) :=
  (∑ i ∈ tests s xs.sum, forget (b i).integral) = doubleFactor s • InducedWeak s xs q v

variable {X : Cases s xs → Type u}
  [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, TopologicalSpace (X j)]
  {t : ∀ j, D → X j →L[ℂ] X j}

theorem WeakAC.test_sum (hx : ∀ j, A.has (t j) (forget (b j.val).integral)) :
    A.has (piAct t) (∑ j ∈ tests s xs.sum, forget (b j).integral) := by
  rw [← Finset.sum_attach]
  exact A.sum hx

theorem WeakAC.lemma_10_6_abc
    {I : Type} [Fintype I] {Y : I → Type u}
    [∀ j, AddCommGroup (Y j)] [∀ j, Module ℂ (Y j)] [∀ j, TopologicalSpace (Y j)]
    {r : ∀ j, D → Y j →L[ℂ] Y j}
    (hc : (Fintype.card I : ℤ) = doubleFactor s)
    (hx : ∀ j, A.has (t j) (forget (b j.val).integral))
    (hy : ∀ j, A.has (r j) (InducedWeak s xs q v))
    (hiso : ∃ e : (∀ j, X j) ≃L[ℂ] (∀ j, Y j),
      ∀ k x, e (piAct t k x) = piAct r k (e x)) :
    Total s xs q v b := by
  obtain ⟨e,he⟩ := hiso
  unfold Total
  rw [← hc]
  have hm := A.equiv (WeakAC.test_sum hx) (A.sum (a := fun _ ↦ InducedWeak s xs q v) hy) e he
  simpa using hm

end BMSZ.Analysis.SectionTen
