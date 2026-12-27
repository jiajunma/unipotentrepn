import CombUnipotent.Analysis.IntegralCycleReflectionOrigin

/-! # Transporting a full admissible realization across the actual row of (3.16) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep Symplectic
open scoped Classical Fibres
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

universe u
variable {G : Type} [Group G] {S A : Stage} {x : ℕ} {xs ys : DualPart}
  {s t : PolarOrbit.Cover G S.space} {η : G →* ℂ} {O : OrbitRanks S.V ys}
  {ρ σ : S.native.K → G} {I : Type*} [Fintype I] {P : Paths S.V S.G I}
  (J : Indexed s O) (hρ : Covers s ρ) (hn : Normal s η) (hc : Correction s η)
  {Y : Smooth S} {X : Smooth A} {p : Paint (x :: xs)}
  (T : InductionStep.Theta S X x) (c : T.Characters p)
  (hs : p.Realizes S) (ha : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
  (hp : P.Doubles) (hm : ∀ k, s.rep (ρ k) = (S.native.defining.data.rep k).val)

theorem valid_of_pair {V K : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {O : OrbitRanks V ys}
    {ρ : K → G} (J : Indexed s O) (hρ : Covers s ρ) {b : Kind}
    (hr : Realizes C b) (hc : Correction s η) {M : Type u} [AddCommGroup M] [Module (Poly V) M]
    {v : K → M →+ M} {w : MarkedCycle} (hw : w ≠ 0)
    (h : ((associated J hρ).value v,w) ∈ paired s O b η) : Valid s ρ ys v := by
  by_contra hv
  have he : (associated J hρ).value v = 0 := by
    change ((reduced J).data hρ).value v = 0
    rw [Data.value,dite_eq_right (show ¬((reduced J).data hρ).good v from hv)]
  exact hw (paired_unique J hr hc h (paired s O b η).zero_mem he)

include hn hc in
theorem RealizedPair.change {q : Paint xs} (a : q.Realizes S)
    (B : Indexed t O) (hσ : Covers t ρ) (h : s.rep = t.rep)
    (hn' : Normal t η) (hc' : Correction t η)
    (hy : RealizedPair J hρ P η Y) : RealizedPair B hσ P η Y := by
  obtain ⟨F,f,hf,hx⟩ := hy
  obtain ⟨hN,⟨n,hh⟩,v,he,d,hd⟩ := valid_iff.mp hf
  rw [← he] at hx
  have hu := paint_free a
  have hw := stage_kind S
  have hj := below_pair J hw hc hn hρ hd hh hx le_rfl (fun i ↦ hu.weak_le_one i)
  have hz : ((J.reduced hn).associated hρ).value (v ∘ ρ) = S.cycle :=
    paired_unique J hw hc hj.1 hx rfl
  obtain ⟨ha,_,hp,_⟩ := change_pair h J B hw hn hc hn' hc' hd hρ hσ hh
    (change_compatible h d) hx le_rfl hu
  rw [hz,he] at hp
  exact ⟨F,f,valid_iff.mpr ⟨hN,⟨n,hh⟩,v,he,_,ha⟩,hp⟩

theorem input_pair {s : PolarOrbit.Cover G A.space} {O : OrbitRanks A.V ys}
    (J : Indexed s O) {ρ : A.native.K → G} (hρ : Covers s ρ)
    (hn : Normal s η) (hc : Correction s η) {P : Paths A.V A.G I} (hp : P.Doubles)
    (hm : ∀ k, s.rep (ρ k) = (A.native.defining.data.rep k).val)
    (c : T.Characters p) (hs : p.Realizes S) (ha : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
    (h : RealizedPair J hρ P η X) :
    ∃ (F : Layers A.V X.E) (g : Layers.Good P A.native.K.subtype (⇑T.input) F),
      Valid s ρ ys g.compact ∧ ((associated J hρ).value g.compact,
        SectionTen.source A.cycle (p.program hs ha hd).before) ∈ paired s O A.sig.kind η := by
  obtain ⟨F,f,hf,hw⟩ := h
  have ht := (p.twists hs ha hd).1
  rw [ht]
  refine ⟨F,?_⟩
  cases he : p.before
  · rw [InductionStep.Theta.input,c.before_one he,UnitaryCharacter.trivial_twist]
    exact ⟨f,hf,hw⟩
  have hA : OrthogonalSign A := by
    unfold OrthogonalSign
    rw [T.descent.dual]
    rcases (p.program hs ha hd).pre (ht.trans he) with h|h <;> simp [h,Kind.dual]
  simpa only [SectionTen.source,ite_true,pow_one] using
    native_pair J hn hc hρ hm hA (stage_kind A) f hp 1 1 T.before
      (fun k ↦ (c.before_det he k).trans (Characters.native_det A k).symm) hf hw (paint_free ha)

def predicted (B : Program S A) : MarkedCycle :=
  MYD.formula S.sig.kind B.orbit A.signs S.signs (SectionTen.source A.cycle B.before)

theorem predicted_ne (B : Program S A) : predicted B ≠ 0 := by
  intro hz
  apply B.visible
  rw [← B.formula_eq,show MYD.formula S.sig.kind B.orbit A.signs S.signs
    (SectionTen.source A.cycle B.before) = 0 from hz,map_zero]

theorem predicted_free (B : Program S A) (h : MultiplicityFree A.cycle) :
    MultiplicityFree (predicted B) :=
  (h.source B.before).formula (test_data B.setup.part B.setup.star_even B.member B.in_tests).2.2
    _ _ _

def admits (P : Paths S.V S.G I) (η : G →* ℂ)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    (u : S.G →* (Z →L[ℂ] Z)) (w : MarkedCycle) : Prop :=
  ∃ (F : Layers S.V Z) (f : Layers.Good P S.native.K.subtype (⇑u) F),
    ((associated J hρ).value f.compact,w) ∈ paired s O S.sig.kind η

include hn hc c hp hm in
theorem output_character {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [ContinuousSMul ℂ Z] {u : S.G →* (Z →L[ℂ] Z)}
    (h : admits J hρ P η u (predicted (p.program hs ha hd))) :
    ∃ (F : Layers S.V Z) (g : Layers.Good P S.native.K.subtype (⇑(T.after.twist u)) F),
      Valid s ρ ys g.compact ∧
      ((associated J hρ).value g.compact,S.cycle) ∈ paired s O S.sig.kind η := by
  obtain ⟨F,f,hw⟩ := h
  let B := p.program hs ha hd
  have hf := valid_of_pair J hρ (stage_kind S) hc (predicted_ne B) hw
  have ht : B.after = p.after := (p.twists hs ha hd).2
  have he : outputMap p.after (predicted B) = S.cycle := ht ▸ B.formula_eq
  refine ⟨F,?_⟩
  rw [← he]
  cases e : p.after
  · rw [c.after_one e,UnitaryCharacter.trivial_twist]
    exact ⟨f,hf,hw⟩
  have hS : OrthogonalSign S := B.post (ht.trans e)
  simpa only [outputMap,ite_true,pow_one,pow_zero] using
    native_pair J hn hc hρ hm hS (stage_kind S) f hp 0 1 T.after
      (fun k ↦ (c.after_det e k).trans (Characters.native_grade S k).symm)
      hf hw (predicted_free B (paint_free ha))

include hn hc c hp hm in
theorem output_pair
    (h : admits J hρ P η (Symplectic.full T.Ω T.input) (predicted (p.program hs ha hd))) :
    RealizedPair J hρ P η T.rep :=
  output_character J hρ hn hc T c hs ha hd hp hm h

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
