import CombUnipotent.Analysis.IntegralTenTotal
import CombUnipotent.Orbit.GeometricMap
import CombUnipotent.MYD.TypedTwist

/-! # Wavefront induction at the two actual signatures of Section 10 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open Module BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS
open ClassicalSpace Isotropic RealClasses
open scoped Classical

universe u u'

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {hp : Isotropic C P}
  {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
  {G D : Type*} {A : WeakAC.{u} G} {B : WeakAC.{u'} D}
  {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {Y : Type u'} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {t : G → X →L[ℂ] X} {r : D → Y →L[ℂ] Y}

/-- External representation-theoretic inputs of Proposition 9.5 at one
pair of actions. Wavefront cycles are indexed by real matrix classes.
No rule on diagrams, injectivity, or value of a multiplicity is required. -/
structure WavefrontInduction (hp : Isotropic C P) (s : Kind) (ys : DualPart)
    (A : WeakAC.{u} G) (B : WeakAC.{u'} D)
    (t : G → X →L[ℂ] X) (r : D → Y →L[ℂ] Y) where
  before : OrbitCycle hp.adapted.space ys → Prop
  after : OrbitCycle C (induceComplex s (finrank ℂ P) ys) → Prop
  source_sv : ∀ u, A.has t u → ∃ m, before m ∧ encode m = u
  transfer : ∀ m, before m →
    ∃ a : RealClasses hp.adapted.space ys → OrbitCycle C (induceComplex s (finrank ℂ P) ys),
      (∀ z ∈ m.support, ∃ (N : Module.End ℂ (middle C P))
        (hn : RealElement hp.adapted.space N) (hc : HasColumns N ys),
        ofMatrix hn hc = z ∧ hp.GeometricCycle N (a z)) ∧
      after (∑ z ∈ m.support, m z • a z)
  target_sv : ∀ n, after n → B.has r (encode n)

namespace WavefrontInduction

theorem proposition_9_5 (W : WavefrontInduction hp s xs A B t r)
    (hs : RowType C s 0) (hk : 0 < finrank ℂ P) (hb : second xs ≤ finrank ℂ P)
    {w : SYD.Cycle} (hw : A.has t w) :
    B.has r (inductionMap s (finrank ℂ P) w) := by
  obtain ⟨m,hm,rfl⟩ := W.source_sv w hw
  obtain ⟨a,ha,ht⟩ := W.transfer m hm
  rw [hp.geometric_eq_938 hs hk hb m a ha] at ht
  rw [← hp.encode_map hs hk hb m]
  exact W.target_sv _ ht

/-- The rank in the geometric transfer is forced by the two real forms. -/
theorem rank (hp : Isotropic C P) (hs : hp.adapted.space.gradingSignature = q)
    (hd : C.gradingSignature = finalSig s xs q) :
    finrank ℂ P = kappa s xs.sum (q.1 + q.2) := by
  rw [hp.signature,hs] at hd
  exact congrArg Prod.fst (add_left_cancel hd)

theorem induced (W : WavefrontInduction hp s.dual (DualPart.momentDescent xs (q.1+q.2))
    A B t r) (h : Setup s xs q) (hs : RowType C s.dual 0)
    (hq : hp.adapted.space.gradingSignature = q)
    (hd : C.gradingSignature = finalSig s xs q) (hv : A.has t (forget v)) :
    B.has r (InducedWeak s xs q v) := by
  have hr := rank hp hq hd
  have hk := h.good.kappa_pos h.part.sorted h.size
  have hb := h.good.kappa_ge h.part.sorted
  rw [← hr] at hk hb
  rw [InducedWeak,← hr]
  exact W.proposition_9_5 hs hk hb hv

/-- The marking twist of (9.23), in particular the determinant, leaves
the target weak cycle unchanged even for virtual input. -/
theorem twist (s : Kind) (xs : DualPart) (q : Signs) (v : MarkedCycle)
    {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    InducedWeak s xs q (ACResult.linearTwist a b v) = InducedWeak s xs q v := by
  unfold InducedWeak
  exact congrArg _ (DFunLike.congr_fun (forget_twist ha hb) v)

end WavefrontInduction

end BMSZ.Analysis.SectionTen
