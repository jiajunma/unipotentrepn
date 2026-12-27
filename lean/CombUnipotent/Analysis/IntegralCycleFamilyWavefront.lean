import CombUnipotent.Analysis.IntegralCycleFamilyRanks

/-! # The actual source filtration in the wavefront comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open BMSZ.Orbit.SYD Isotropic

variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
  {A U R : ClassicalGroup} {F : ClassicalGroup.Family A U R s xs q}
  {k : Cases s xs} (u : F.Coordinates k)

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {t : A.G → X →L[ℂ] X} {r : U.G → Y →L[ℂ] Y}

/-- The classical input at the two given actions. The source
correspondence is queried only on ranks measured on an actual
good filtration. The transfer takes place on real matrix classes. -/
structure RealTransfer (t : A.G → X →L[ℂ] X) (r : U.G → Y →L[ℂ] Y) where
  before : real_source u → Prop
  after : real_target u → Prop
  source_sv : ∀ m, ranked (F.phase k).source (DualPart.momentDescent xs (q.1+q.2))
    t (RealClasses.encode m) → before m
  transfer : ∀ m, before m →
    ∃ a, at_support u m a ∧ after (∑ z ∈ m.support, m z • a z)
  target_sv : ∀ n, after n → F.W.has r (RealClasses.encode n)

/-- The general formulation of Proposition 9.5 specializes to the
rank formulation as soon as the source weak theory reads the filtration. -/
def RealTransfer.of_induction [ContinuousSMul ℂ X] {C : WeakAC.{0} A.G}
    (hc : accepts (F.phase k).source (DualPart.momentDescent xs (q.1+q.2)) C)
    (W : WavefrontInduction (flag u) s.dual
      (DualPart.momentDescent xs (q.1+q.2)) C F.W t r) : RealTransfer u t r where
  before := W.before
  after := W.after
  source_sv m hm := by
    obtain ⟨n,hn,he⟩ := W.source_sv _ (hc hm)
    exact RealClasses.encode_injective he ▸ hn
  transfer := W.transfer
  target_sv := W.target_sv

variable (h : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

include h hv in
theorem from_ranks (W : RealTransfer u t r)
    (hw : ranked (F.phase k).source (DualPart.momentDescent xs (q.1+q.2))
      t (MYD.forget v)) :
    F.W.has r (InducedWeak s xs q v) := by
  have hs := W.source_sv (source_classes u v) (by rw [source_encoding u hv]; exact hw)
  obtain ⟨a,ha,hg⟩ := W.transfer _ hs
  exact transfer_at u h hv (source_encoding u hv) ha ▸ W.target_sv _ hg

section
variable {π : A.G →* (X →L[ℂ] X)}
  (hb : (assignment (F.phase k).source
    (DualPart.momentDescent xs (q.1+q.2))).has π v)

include h hv hb

theorem from_actual (W : RealTransfer u (⇑π) r) :
    F.W.has r (InducedWeak s xs q v) :=
  from_ranks u h hv W (ranks _ hb)

theorem from_determinant [ContinuousSMul ℂ X] (δ : Bool)
    (W : RealTransfer u (byCharacter (choice A δ) (⇑π)) r) :
    F.W.has r (InducedWeak s xs q v) :=
  from_ranks u h hv W (determinant_ranks _ δ hb)

end

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
