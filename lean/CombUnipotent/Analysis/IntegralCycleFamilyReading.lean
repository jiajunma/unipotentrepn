import CombUnipotent.Analysis.IntegralCycleFamilyProjection

/-! # Reading the surviving markings before equality is known -/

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

variable {H : Type} [Group H] {S : ClassicalGroup} {xs : DualPart}
  {s t : PolarOrbit.Cover H S.space} {ν : H →* ℂ}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {v : S.G →* (X →L[ℂ] X)} {w : MarkedCycle}
  (J : Indexed s (orbitRanks S.space xs))
  {τ : S.native.K → H} (hτ : Covers s τ)
  (fS : (S.native.cover.proj.ker : Set S.G).Finite)

theorem kind (S : ClassicalGroup) : Realizes S.space S.sig.kind := by
  rw [Realizes,S.native.matched.d,S.native.matched.eps,Polar.Lie.sign,Polar.Lie.grading,
    Polar.Lie.diagonal]
  cases S.sig.kind <;> exact ⟨rfl,rfl⟩

theorem valid (S : ClassicalGroup) :
    RootDensity.Valid S.sig.kind S.space.gradingSignature.1 S.space.gradingSignature.2 := by
  rw [S.native.matched.signature]
  exact S.sig.valid

/-- The first integral quotient is allowed to lose constituents. This keeps
the actual surviving class and its marking on the same filtration. -/
def Marked (v : S.G →* (X →L[ℂ] X)) (ν : H →* ℂ) (w : MarkedCycle) : Prop :=
  MultiplicityFree w ∧ ∃ (F : Layers S.V X)
    (f : Layers.Good (S.native.paths fS) S.native.K.subtype (⇑v) F),
    Valid s τ xs f.compact ∧
    ((associated J hτ).value f.compact,w) ∈ paired s (orbitRanks S.space xs) S.sig.kind ν

variable (hn : Normal s ν) (hc : Correction s ν)
  {C : InductionStep.Associated.{0} S.G}

include hn hc in
theorem Marked.change (L : Indexed t (orbitRanks S.space xs)) (hτ' : Covers t τ)
    (h : s.rep = t.rep) (hn' : Normal t ν) (hc' : Correction t ν)
    (u : Marked J hτ fS v ν w) : Marked L hτ' fS v ν w := by
  obtain ⟨hw,F,f,hf,hx⟩ := u
  obtain ⟨hN,⟨n,hh⟩,z,he,d,hd⟩ := valid_iff.mp hf
  rw [← he] at hx
  have hu := below_pair J (kind S) hc hn hτ hd hh hx le_rfl (fun i ↦ hw.weak_le_one i)
  have hz : ((J.reduced hn).associated hτ).value (z ∘ τ) = w :=
    paired_unique J (kind S) hc hu.1 hx rfl
  obtain ⟨ha,_,hp,_⟩ := change_pair h J L (kind S) hn hc hn' hc' hd hτ hτ' hh
    (change_compatible h d) hx le_rfl hw
  rw [hz,he] at hp
  exact ⟨hw,F,f,valid_iff.mpr ⟨hN,⟨n,hh⟩,z,he,_,ha⟩,hp⟩

/-- On the portion of the category used here, the cycle theory reads actual
admissible stabilizer lines with the indicated markings. -/
def Reads (ν : H →* ℂ) (C : InductionStep.Associated.{0} S.G) : Prop :=
  ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {u : S.G →* (Y →L[ℂ] Y)} {p : MarkedCycle},
    (∀ y, Continuous fun g ↦ u g y) → Layers.Admits S.dk S.native.K.subtype u →
      Marked J hτ fS u ν p → C.has u p

/-- The bounded category computed by the actual graded assignment. -/
def computed (hn : Normal s ν) : InductionStep.Associated.{0} S.G :=
  PolynomialImage.strong (Layers.theory (S.native.paths fS) S.dk S.native.K.subtype
    ((J.reduced hn).associated hτ))

include hc in
theorem reads_computed : Reads J hτ fS ν (computed J hτ fS hn) := by
  intro Y _ _ _ u p hcont hu hp
  obtain ⟨hw,F,f,hf,hx⟩ := hp
  obtain ⟨hN,⟨n,hh⟩,z,he,d,hd⟩ := valid_iff.mp hf
  rw [← he] at hx
  have h := below_pair J (kind S) hc hn hτ hd hh hx le_rfl (fun i ↦ hw.weak_le_one i)
  have hz : ((J.reduced hn).associated hτ).value (z ∘ τ) = p :=
    paired_unique J (kind S) hc h.1 hx rfl
  rw [he] at hz
  exact ⟨hcont,hu,F,f,hf,hz⟩

include hn hc in
theorem Reads.change (L : Indexed t (orbitRanks S.space xs)) (hτ' : Covers t τ)
    (h : s.rep = t.rep) (hn' : Normal t ν) (hc' : Correction t ν)
    (r : Reads J hτ fS ν C) : Reads L hτ' fS ν C :=
  fun hcont hu hp ↦ r hcont hu (Marked.change L hτ' fS hn' hc' J hτ h.symm hn hc hp)

variable (B : Indexed (dualCover t) (orbitRanks S.space xs))
  (hτ' : Covers (dualCover t) τ)
  (hn' : Normal (dualCover t) ν) (hc' : Correction (dualCover t) ν)

include hn' hc' in
/-- No saturation argument is needed at this point. The effective lower
class already gives a paired marking, possibly strictly smaller. -/
theorem submark (h : Dominated B hτ' fS v ν w) :
    ∃ p, Marked B hτ' fS v ν p ∧ p ≤ w := by
  obtain ⟨hw,Y,F,f,hy,hf,hb⟩ := h
  obtain ⟨hN,⟨n,hh⟩,z,he,d,hd⟩ := valid_iff.mp hf
  rw [← he] at hb
  obtain ⟨hp,hle,_⟩ :=
    below_pair B (kind S) hc' hn' hτ' hd hh hy hb (fun i ↦ hw.weak_le_one i)
  rw [he] at hp hle
  exact ⟨_,⟨hw.of_le hle (fun i ↦ (paired_component hp i).1),F,f,hf,hp⟩,hle⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
