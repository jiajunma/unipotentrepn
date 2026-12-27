import CombUnipotent.Analysis.IntegralCycleFamilyEstimates

/-! # Reading the full class of each entry after the marked comparison -/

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

variable {A S U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {w : MarkedCycle}
  {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
  {C : InductionStep.Associated.{0} S.G}

theorem Bound.output (a : S.CoverData) (hd : A.sig.kind = S.sig.kind.dual)
    (e : interpretation a xs C) (h : Bound a xs Ω π w)
    (hw : C.has (Symplectic.full Ω π) w) : onOrbit a xs (Symplectic.full Ω π) w := by
  have ht := (law hd).right
  obtain ⟨v,hv,_⟩ := submark a.finite (tgtIndex S A xs) (tgt_covers a.standard.line A)
    ht.1 ht.2 h
  have he := target_reads a hd e (full_strong π Ω continuous_id)
    (full_domain Ω) hv
  rw [C.unique he hw] at hv
  exact Marked.change (tgtIndex S A xs) (tgt_covers a.standard.line A) a.finite ht.1 ht.2
    (index S xs) (shared_covers a) rfl (shared_normal S) (shared_correction S) hv

/-- An equality in the marked diagram determines the complete stabilizer
class of this entry, using its own oscillator, twist and compact action. -/
def Transfer (e : ClassicalGroup.Entry A) (xs : DualPart)
    (π : A.G →* (X →L[ℂ] X)) (w : MarkedCycle) : Prop :=
  ∀ a : e.S.CoverData, e.C.has (Symplectic.full e.B (e.γ.twist π)) w →
    onOrbit a xs (Symplectic.full e.B (e.γ.twist π)) w

variable (F : ClassicalGroup.Family A U R s xs q)

theorem entry (a : A.CoverData) (h : Setup s xs q)
    (ht : Tests F) (hc : Readings F)
    (hu : Layers.Admits A.dk A.native.K.subtype π)
    (hw : onOrbit a (DualPart.momentDescent xs (q.1+q.2)) π w)
    (k : Cases s xs) :
    Transfer (F.entry k) xs π (MYD.formula s xs q k.val.1 (SectionTen.source w k.val.2)) := by
  have ho (hb : k.val.2 = true) : A.sig.kind = .B ∨ A.sig.kind = .D := by
    rw [(F.d k).src,F.kind k]
    rcases switched k hb with hs|hs <;> simp [hs,Kind.dual]
  have hp := twist a (F.γ k) ho (from_compact _ _ (ht k)) hw
  have hi := (test_data (q := q) h.part h.star_even (Submodule.zero_mem _) k.prop).1
  have hM := (dimension _ (F.signs k)).trans hi
  have hr := h.good.1
  rw [← dimension _ F.source] at hp hr
  have hf : Partition (BMSZ.Orbit.orthogonal (F.S k).sig.kind) xs := (F.kind k).symm ▸ h.part
  have hm := F.phase k
  have b := bound hm.middle hm.source (F.d k).src (F.d k).D
    (hm.first.normalized hm.middle.standard hm.source.standard (.inl (F.d k).src))
    hf hr hM.symm (twist_admits hu continuous_subtypeVal (F.γ k)) hp
  rw [F.kind k,F.source,F.signs k] at b
  exact fun _ ↦ Bound.output hm.middle (F.d k).src (hc k).1 b

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
