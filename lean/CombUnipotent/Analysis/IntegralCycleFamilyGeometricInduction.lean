import CombUnipotent.Analysis.IntegralCycleFamilyMiddle

/-! # Real induction at the null flag of the open orbit -/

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

abbrev real_target :=
  OrbitCycle U.space (induceComplex s.dual (finrank ℂ u.split.flag)
    (DualPart.momentDescent xs (q.1+q.2)))

theorem ranges (h : Setup s xs q) :
    0 < finrank ℂ u.split.flag ∧
      second (DualPart.momentDescent xs (q.1+q.2)) ≤ finrank ℂ u.split.flag := by
  rw [u.split.rank]
  exact ⟨h.good.kappa_pos h.part.sorted h.size,h.good.kappa_ge h.part.sorted⟩

theorem unique_rule (h : Setup s xs q) :
    ∃! G : real_source u →ₗ[ℤ] real_target u,
      (flag u).GeometricRule s.dual (DualPart.momentDescent xs (q.1+q.2)) G :=
  (flag u).geometric_unique (row_type (F := F) (k := k)) (ranges u h).1 (ranges u h).2

variable (h : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

include h hv in
/-- Every rule satisfying the two geometric conditions of Appendix A
gives the same integral coefficients, even on virtual inputs. -/
theorem transfer_rule {G : real_source u →ₗ[ℤ] real_target u}
    (hG : (flag u).GeometricRule s.dual (DualPart.momentDescent xs (q.1+q.2)) G) :
    Function.Injective G ∧
      RealClasses.encode (G (source_classes u v)) = InducedWeak s xs q v := by
  obtain ⟨hi,he⟩ := (flag u).geometric_formula (row_type (F := F) (k := k))
    (ranges u h).1 (ranges u h).2 hG
  exact ⟨hi,by rw [he,u.split.rank,source_encoding u hv]; rfl⟩

abbrev contributions :=
  RealClasses (flag u).adapted.space (DualPart.momentDescent xs (q.1+q.2)) → real_target u

def at_support (m : real_source u) (a : contributions u) :=
  ∀ z ∈ m.support, ∃ (N : Module.End ℂ (middle U.space u.split.flag))
    (hn : RealElement (flag u).adapted.space N)
    (hc : HasColumns N (DualPart.momentDescent xs (q.1+q.2))),
      RealClasses.ofMatrix hn hc = z ∧ (flag u).GeometricCycle N (a z)

include h hv in
/-- The transfer needs the geometric formula only on the finite support
of the actual source cycle. -/
theorem transfer_at {m : real_source u} {a : contributions u}
    (hm : RealClasses.encode m = MYD.forget v) (ha : at_support u m a) :
    RealClasses.encode (∑ z ∈ m.support, m z • a z) = InducedWeak s xs q v := by
  have ht := row_type (F := F) (k := k)
  obtain ⟨hr,hb⟩ := ranges u h
  rw [(source_unique u hv m).mp hm] at ha ⊢
  rw [(flag u).geometric_eq_938 ht hr hb _ a ha,
    (flag u).encode_map ht hr hb,source_encoding u hv,u.split.rank]
  rfl

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {t : A.G → X →L[ℂ] X} {r : U.G → Y →L[ℂ] Y} {C : WeakAC.{0} A.G}

include h hv in
theorem weak_induction (W : WavefrontInduction (flag u) s.dual
    (DualPart.momentDescent xs (q.1+q.2)) C F.W t r) (hs : C.has t (MYD.forget v)) :
    F.W.has r (InducedWeak s xs q v) := by
  obtain ⟨m,hm,he⟩ := W.source_sv _ hs
  obtain ⟨a,ha,hg⟩ := W.transfer m hm
  exact transfer_at u h hv he ha ▸ W.target_sv _ hg

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
