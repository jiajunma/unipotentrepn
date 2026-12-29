import CombUnipotent.Analysis.IntegralBundleSummation

/-!
# Incidence at prescribed representatives for the two successive lifts

We separate the existence of the three orbit representatives from that
of the two connecting maps. The latter is an equivalence with the two
signed descents. Thus the two maps may be chosen with exactly the same
intermediate endomorphism. No conjugacy choices go into the rank formula.
-/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Bundle
open Module BMSZ.Orbit
open BMSZ.Analysis BMSZ.Analysis.SectionTen.Moment
open SYD (Descends Typed cols signatures base)
open scoped Classical

variable {W G : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [Group G] {D : ClassicalSpace W} {s : Cover G D}
  {y : Module.End ℂ W} {E F J : SYD} {xs : DualPart} {k : Kind}

theorem finish_descends (E : SYD) (p : Signs) : Descends (finish E p) E :=
  SYD.CutTail.descends (a := (0,0))
    ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,(SYD.remove_zero E).symm⟩

theorem drop_descends {e : Signs} (hc : Cut E e) : Descends (drop E e) E :=
  SYD.CutTail.descends (a := e) ⟨hc.2,rfl⟩

theorem reads_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {x : Module.End ℂ V} (hr : Graded.Realizes C k)
    (hd : C.IsHoweDual D) (hx : x ∈ C.p) (hy : y ∈ D.p) (hc : HasColumns x xs)
    (hc' : HasColumns y (DualPart.momentDescent xs (finrank ℂ W)))
    (h : DualPart.RegularDescent xs (finrank ℂ W)) (hF : Reads C x F) (hE : Reads D y E)
    (ht : Typed k F) (hu : Typed k.dual E) :
    (∃ f, Incident C D xs f ∧ C.momentLeft D f = x ∧ C.momentRight D f = y) ↔
      Descends F E := by
  obtain ⟨_,h₁,rfl⟩ := hF
  obtain ⟨_,h₂,rfl⟩ := hE
  exact incident_iff hr hd hx hy hc hc' h h₁ h₂ ht hu

/-- Representatives, row data and column conditions on a prospective
branch. There is no matching map or bundle action in these fields. -/
structure Representatives (D : ClassicalSpace W) (k : Kind) (xs : DualPart)
    (y : Module.End ℂ W) (E F J : SYD) where
  V : Type
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  [finV : FiniteDimensional ℂ V]
  Z : Type
  [addZ : AddCommGroup Z]
  [modZ : Module ℂ Z]
  [finZ : FiniteDimensional ℂ Z]
  H : Type
  [groupH : Group H]
  K : Type
  [groupK : Group K]
  C : ClassicalSpace V
  P : ClassicalSpace Z
  t : Cover H C
  b : Cover K P
  x : Module.End ℂ V
  z : Module.End ℂ Z
  ys : DualPart
  largeC : Graded.Realizes C k
  largeP : Graded.Realizes P k.dual
  dualC : C.IsHoweDual D
  dualP : P.IsHoweDual C
  py : y ∈ D.p
  px : x ∈ C.p
  pz : z ∈ P.p
  ycols : HasColumns y (DualPart.momentDescent xs (finrank ℂ W))
  xcols : HasColumns x xs
  descent : HasColumns x (DualPart.momentDescent ys (finrank ℂ V))
  zcols : HasColumns z ys
  regC : DualPart.RegularDescent xs (finrank ℂ W)
  regP : DualPart.RegularDescent ys (finrank ℂ V)
  input : Reads D y E
  middle : Reads C x F
  output : Reads P z J
  typeE : Typed k.dual E
  typeF : Typed k F
  typeJ : Typed k.dual J

attribute [instance] Representatives.addV Representatives.modV Representatives.finV
  Representatives.addZ Representatives.modZ Representatives.finZ
  Representatives.groupH Representatives.groupK

namespace Representatives
variable (r : Representatives D k xs y E F J)

def Maps (f : r.V →ₗ[ℂ] W) (g : r.Z →ₗ[ℂ] r.V) : Prop :=
  (Incident r.C D xs f ∧ r.C.momentLeft D f = r.x ∧ r.C.momentRight D f = y) ∧
  (Incident r.P r.C r.ys g ∧ r.P.momentLeft r.C g = r.z ∧ r.P.momentRight r.C g = r.x)

theorem maps_iff : (∃ f g, r.Maps f g) ↔ Descends F E ∧ Descends J F := by
  have h₁ := reads_iff r.largeC r.dualC r.px r.py r.xcols r.ycols r.regC
    r.middle r.input r.typeF r.typeE
  have h₂ := reads_iff r.largeP r.dualP r.pz r.px r.zcols r.descent r.regP
    r.output r.middle r.typeJ (by simpa using r.typeF)
  rw [← h₁,← h₂]
  constructor
  · rintro ⟨f,g,hf,hg⟩
    exact ⟨⟨f,hf⟩,⟨g,hg⟩⟩
  · rintro ⟨⟨f,hf⟩,⟨g,hg⟩⟩
    exact ⟨f,g,hf,hg⟩

theorem forbidden (h : ¬ Descends F E ∨ ¬ Descends J F) (f g) : ¬r.Maps f g := by
  intro hfg
  have := r.maps_iff.mp ⟨f,g,hfg⟩
  exact h.elim (· this.1) (· this.2)

def path (s : Cover G D) (h : Descends F E ∧ Descends J F) : Path s xs y E F J :=
  let e := r.maps_iff.mpr h
  let w := e.choose_spec.choose_spec
  { V := r.V, Z := r.Z, H := r.H, K := r.K, C := r.C, P := r.P
    t := r.t, b := r.b, ys := r.ys
    f := e.choose, g := e.choose_spec.choose
    first := w.1.1, second := w.2.1
    input := w.1.2.2, same := w.1.2.1.trans w.2.2.2.symm
    sourceRows := r.input
    middleRows := w.1.2.1.symm ▸ r.middle
    finalRows := w.2.2.1.symm ▸ r.output }

def naivePath (s : Cover G D) (h : Descends F E ∧ Descends J F) (t' : Cover r.H r.C)
    (hp : KernelPair r.t t') (hn : finrank ℂ r.V = r.ys.tail.sum) : NaivePath s xs y E F J :=
  { r.path s h with next := t', pair := hp, naive := hn }

end Representatives

/-- The input for a naive return includes the kernel law but only
requires orbit representatives at the three vertices. -/
structure NaiveRepresentatives (D : ClassicalSpace W) (k : Kind) (xs : DualPart)
    (y : Module.End ℂ W) (E F J : SYD) extends Representatives D k xs y E F J where
  next : Cover H C
  pair : KernelPair t next
  naive : finrank ℂ V = ys.tail.sum

def choicesOfRepresentatives (s : Cover G D) (hw : finrank ℂ W = (cols E).sum)
    (bd : k = .B ∨ k = .D → ∀ p ∈ signatures k xs.sum, base E ≤ p →
      ∀ e, Cut (finish E p) e →
        {r : Representatives D k xs y E (finish E p) (drop (finish E p) e) //
          ∀ i, r.t.vacuum i = 1})
    (cm : k = .C ∨ k = .M → (cols E).sum ≠ xs.tail.sum → ∀ e, Cut E e →
      NaiveRepresentatives D k xs y E (drop E e) (finish (drop E e) (target k xs E))) :
    Choices s k xs y E where
  size := hw
  bd ho p hp hb e hc :=
    let r := bd ho p hp hb e hc
    ⟨r.val.path s ⟨finish_descends _ _, drop_descends hc⟩, r.property⟩
  cm ho hn e hc :=
    let r := cm ho hn e hc
    r.toRepresentatives.naivePath s ⟨drop_descends hc, finish_descends _ _⟩ r.next r.pair r.naive

end BMSZ.ClassicalSpace.PolarOrbit.Bundle
