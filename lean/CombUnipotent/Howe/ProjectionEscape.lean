import CombUnipotent.Howe.ProjectionFinite

/-!
# Detecting nonzero matrix support by infinite dimension

A finite family of homogeneous generators over the scalars sees
only finitely many degrees. Stabilization then holds in the original
filtration, whose union is dense in the given smooth action.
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

open Module

variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]

def layerValue (F : Layers V X) (n : ℕ) : F.Gr →ₗ[ℂ] X ⧸ F.space n :=
  F.lower.liftQ ((F.space n).mkQ.comp ((LinearMap.proj (n+1)).comp F.sections.subtype))
    fun _ hz ↦ (Submodule.Quotient.mk_eq_zero _).mpr (hz n)

theorem layers_stop (F : Layers V X) [FiniteDimensional ℂ F.Gr] :
    ∃ N, ∀ n ≥ N, F.space (n+1) ≤ F.space n := by
  obtain ⟨r,b,hb⟩ := Module.Finite.exists_fin (R := ℂ) (M := F.Gr)
  choose z hz using fun j ↦ F.lower.mkQ_surjective (b j)
  choose k hk using fun j ↦ (z j).prop.2
  refine ⟨Finset.univ.sup k,fun n hn ↦ ?_⟩
  have h : ⊤ ≤ LinearMap.ker (layerValue F n) := by
    rw [← hb, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    rw [← hz j]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (z j).val (n+1) ∈ F.space n
    rw [hk j (n+1) ((Finset.le_sup (f := k) (Finset.mem_univ j)).trans
      (hn.trans (Nat.le_succ _)))]
    exact (F.space n).zero_mem
  intro x hx
  have e := h (show F.term (n+1) ⟨x,hx⟩ ∈ ⊤ from trivial)
  change (F.space n).mkQ (if n+1 = n+1 then x else 0) = 0 at e
  rw [ite_eq_left rfl] at e
  exact (Submodule.Quotient.mk_eq_zero _).mp e

theorem finite_of_graded (F : Layers V X) [FiniteDimensional ℂ F.Gr]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [T2Space X]
    (hd : Dense (Fock.alg F : Set X)) (hf : ∀ n, FiniteDimensional ℂ (F.space n)) :
    FiniteDimensional ℂ X := by
  obtain ⟨N,hN⟩ := layers_stop F
  have h : Fock.alg F ≤ F.space N := by
    refine iSup_le fun n ↦ ?_
    induction n with
    | zero => exact F.mono (Nat.zero_le _)
    | succ n ih =>
      rcases le_or_gt N n with hn | hn
      · exact (hN n hn).trans ih
      exact F.mono hn
  have := hf N
  have hs := (F.space N).isClosed_of_finiteDimensional
  have e : F.space N = ⊤ := eq_top_iff.mpr fun x _ ↦ closure_minimal h hs (hd x)
  exact Module.Finite.of_surjective (F.space N).subtype fun x ↦
    ⟨⟨x,by rw [e]; trivial⟩,rfl⟩

attribute [local instance] dk_compact dk_count dk_finite dk_right dk_open

variable {ys : DualPart} (p : Paint ys) [TopologicalSpace X]
  {t : (groupAt p.kind p.sign).G →* (X →L[ℂ] X)} {v : MarkedCycle}

theorem nonzero_support (h : (paintCycles p).has t v) (hi : ¬ FiniteDimensional ℂ X)
    (F : Layers (groupAt p.kind p.sign).V X)
    (g : Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t F) :
    ∃ x, Moment.point x ∈ Module.support (Poly (groupAt p.kind p.sign).V) F.Gr ∧ x ≠ 0 := by
  by_contra! hz
  have a := h.1.2.1
  have := a.group
  have := a.poly
  have := a.separated
  have := finite_of_origin (d := atCover p) g hz
  exact hi (finite_of_graded F (Fock.dense_alg g a.strong a.average) g.finite)

end BMSZ.Theory.Paper.Howe
