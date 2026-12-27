import CombUnipotent.Analysis.IntegralCycleReflectionWeak
import CombUnipotent.Theory.ParabolicActions

/-! # The two twists of Theorem 7.12(b) in the full group of Lemma 10.6 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open Module BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS
open ClassicalSpace StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment
open Moment.Cycle.Stabilizer
open scoped Classical BMSZ.Cayley.KS.Fibres

universe u
variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}

/-- The second summand uses the determinant on the input to the first lift. -/
theorem Setup.both_predictions (h : Setup s xs q) (hk : s = .C ∨ s = .M)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q) :
    target s xs q v (eqPair (xs.sum/2),false) +
      target s xs q v (eqPair (xs.sum/2),true) = InducedWeak s xs q v := by
  have he := prop_10_5_formula h.good h.part h.size h.row h.star_even hv
  rcases hk with rfl | rfl <;>
    simpa only [target,source,collect,LinearMap.add_apply,LinearMap.comp_apply,InducedWeak,
      doubleFactor,reduceCtorEq,or_self,ite_true,ite_false,Bool.false_eq_true,one_smul] using he

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Group G] {C : ClassicalSpace V} {c : PolarOrbit.Cover G C}
  {D K I : Type*} [Group D] [Group K] [Fintype I] {i : K →* D} {p : Paths V D I}
  {ρ : K → G} {A : WeakAC.{u} D} {ys : DualPart} {O : OrbitRanks V ys}
  {X : Bool → Type u} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
  [∀ j, TopologicalSpace (X j)] [∀ j, ContinuousSMul ℂ (X j)]
  {t : ∀ j, D → X j →L[ℂ] X j} {F : ∀ j, Layers V (X j)}
  {Y : Type u} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {r : D → Y →L[ℂ] Y}

/-- The outer determinant on the second iterated lift in Theorem 7.12(b). -/
def outerDet (π : D →* C.realGroup) (t : ∀ j, D → X j →L[ℂ] X j)
    (j : Bool) : D → X j →L[ℂ] X j :=
  if j then byCharacter (determinant π) (t j) else t j

/-- The isomorphism with normalized induction computes a single sum. -/
theorem WeakAC.Graded.det_sum (ha : A.Graded p i O) (hp : p.Doubles)
    (π : D →* C.realGroup) (hf : Layers.Good p i (t true) (F true))
    {a : Bool → SYD.Cycle} {b : SYD.Cycle}
    (hx : ∀ j, A.has (t j) (a j)) (hr : A.has r b)
    (e : (∀ j, X j) ≃L[ℂ] Y)
    (he : ∀ k z, e (piAct (outerDet π t) k z) = r k (e z)) :
    a false + a true = b := by
  have ht (j) : A.has (outerDet π t j) (a j) := by
    cases j
    · exact hx false
    exact (ha.determinant hf hp π _).mpr (hx true)
  rw [add_comm,← Fintype.sum_bool]
  exact A.equiv (A.sum ht) hr e he

/-- Full orbitwise classes of the two integral lifts before the outer twist. -/
def iterated (J : Moment.Cycle.Indexed c O) (hρ : Moment.Cycle.Covers c ρ)
    (hf : ∀ j, Layers.Good p i (t j) (F j)) (j : Bool) : (full c O).K :=
  (associated J hρ).value (hf j).compact

/-- Supply (7.12b), the weak induced class and the two effective bounds (10.5).
The two integral classes are calculated directly on their good filtrations.
Neither individual weak equality is a hypothesis. -/
theorem WeakAC.Graded.lemma_10_6_det
    {O : OrbitRanks V (doubledOrbit s xs (q.1+q.2))} (ha : A.Graded p i O) (hp : p.Doubles)
    (π : D →* C.realGroup) (J : Moment.Cycle.Indexed c O) (hρ : Moment.Cycle.Covers c ρ)
    (hf : ∀ j, Layers.Good p i (t j) (F j))
    (hd : ∀ j, Moment.Cycle.Valid c ρ (doubledOrbit s xs (q.1+q.2)) (hf j).compact)
    (h : Setup s xs q) (hk : s = .C ∨ s = .M)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hr : A.has r (InducedWeak s xs q v))
    (e : (∀ j, X j) ≃L[ℂ] Y)
    (he : ∀ k z, e (piAct (outerDet π t) k z) = r k (e z))
    (B : Bool → (full c O).K)
    (hb : ∀ j, weak c O (B j) = target s xs q v (eqPair (xs.sum/2),j))
    (hle : ∀ j, iterated J hρ hf j ≤ B j) :
    ∀ j, iterated J hρ hf j = B j := by
  have hx (j) : A.has (t j) (weak c O (iterated J hρ hf j)) :=
    (ha (hf j)).mpr (reads J hρ (hd j))
  have hw := ha.det_sum hp π (hf true) hx hr e he
  intro j
  refine reflect Finset.univ (fun j _ ↦ hle j) ?_ j (Finset.mem_univ _)
  rw [Fintype.sum_bool,Fintype.sum_bool,add_comm,hw,hb,hb,add_comm]
  exact (h.both_predictions hk hv).symm

end BMSZ.Analysis.SectionTen

namespace BMSZ.Theory.ParabolicModel
open Module Orbit Analysis SYD Cayley.KS Analysis.SectionTen _root_.ILS

universe u
variable {D : LocalData} [LocalAssumptions D] {J : ParabolicModel}
  {G : Type*} {A : WeakAC.{u} G} {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G → X →L[ℂ] X} {e : J.Levi}
  {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}

/-- The induced term needed by Lemma 10.6, from the scoped comparison theorems
of Proposition 9.5 on the parabolic of (7.10). -/
theorem induced_weak (hJ : J ∈ D.parabolics) (h : Setup s xs q)
    (hs : J.s = s.dual) (ho : J.xs = DualPart.momentDescent xs (q.1+q.2))
    (hq : J.hp.adapted.space.gradingSignature = q)
    (ht : J.C.gradingSignature = MYD.finalSig s xs q)
    (he : J.restriction e ∈ J.source.bounded)
    (hv : diagrams (J.hp.adapted.row J.hs) (J.source.weak (J.restriction e)) = MYD.forget v)
    (hr : J.target.Presents J.hs A (J.normalized e) t) :
    A.has t (InducedWeak s xs q v) := by
  have hk := WavefrontInduction.rank J.hp hq ht
  have hp : 0 < finrank ℂ J.P := hk.symm ▸ h.good.kappa_pos h.part.sorted h.size
  have hc : second J.xs ≤ finrank ℂ J.P := by
    rw [ho,hk]
    exact h.good.kappa_ge h.part.sorted
  obtain ⟨hb,hw⟩ := prop_9_5 hJ hp hc he
  have hh := hr hb
  rw [hw,hv,hk,hs] at hh
  exact hh

end BMSZ.Theory.ParabolicModel
