import CombUnipotent.Analysis.IntegralCycleFamilyFixed

/-! # Selecting a real form by the first oscillator -/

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

open SquareRoot

section
variable {A U R S : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (F : ClassicalGroup.Family A U R s xs q) (k : Cases s xs)

/-- The first oscillator, including its metaplectic normalization. -/
structure First (S A : ClassicalGroup) where
  l : ℕ
  Ω : Oscillator (S.G × A.G) l
  pair : Symplectic.DualPair S.native.defining A.native.defining Ω
  normalized : S.sig.kind = .M →
    ∃ L : Two.CompactLine S.native.defining,
    ∃ N : Two.CompactLine A.native.defining, Two.Normalized Ω L N

def first : First (F.S k) A :=
  ⟨F.l k,(F.d k).first,(F.d k).D,fun _ ↦ ⟨(F.phase k).middle.standard.line,
    (F.phase k).source.standard.line,(F.phase k).first.normalized
      (F.phase k).middle.standard (F.phase k).source.standard (.inl (F.d k).src)⟩⟩

def place (e : F.S k = S) : First S A := e ▸ first F k

theorem place_entry (e : F.S k = S) (a : S.CoverData)
    (h : FixedReadings F) :
    F.entry k = ⟨S,lines a xs,(place F k e).l,(place F k e).Ω,F.γ k⟩ := by
  subst S
  rw [ClassicalGroup.Family.entry,h.middle k]
  rfl

theorem character_ext {χ ψ : UnitaryCharacter A.G} (h : χ.val = ψ.val) : χ = ψ := by
  cases χ
  cases ψ
  congr

theorem character_at (h : AmbientTests F) :
    (F.γ k).val = choice A k.val.2 :=
  from_compact k.val.2 (F.γ k).val (tests_of_ambient F h k)

theorem unswitched (h : AmbientTests F) (e : k.val.2 = false) :
    F.γ k = UnitaryCharacter.trivial A.G := by
  apply character_ext
  rw [character_at F k h,e]
  rfl
end

variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A} {p : Paint (x :: xs)}
  (s : p.Realizes S) (u : p.tail.Realizes A) (a : S.toClassicalGroup.CoverData)
  (T : InductionStep.Theta S X x) (hd : 2 ≤ S.sig.dim)
  {U R : ClassicalGroup} (F : ClassicalGroup.Family A.toClassicalGroup U R S.sig.kind
    (p.program s u hd).orbit A.signs)

abbrev picked (B : Program S A) : Cases S.sig.kind B.orbit :=
  ⟨B.index,B.in_tests⟩

theorem picked_bit : (picked (p.program s u hd)).val.2 = p.before :=
  (p.twists s u hd).1

theorem picked_before (h : AmbientTests F) (c : T.Characters p) :
    F.γ (picked (p.program s u hd)) = T.before := by
  cases e : p.before
  · rw [c.before_one e]
    exact unswitched F _ h ((picked_bit s u hd).trans e)
  apply character_ext
  rw [character_at F _ h,picked_bit s u hd,e]
  exact MonoidHom.ext fun g ↦ (c.before_det e g).symm

def slot : First S.toClassicalGroup A.toClassicalGroup :=
  ⟨T.l,T.Ω,T.pair,T.normalized⟩

/-- For a pre-existing row it suffices to use the chosen oscillator
on the same matrix model. The cycle assignment and character agree
automatically. -/
theorem selected (h : AmbientTests F) (hc : FixedReadings F) (c : T.Characters p)
    (r : S.cycles = lines a (orbit p))
    (e : F.S (picked (p.program s u hd)) = S.toClassicalGroup)
    (z : place F _ e = slot T) : T.Selected (p.program s u hd) F := by
  change F.entry (picked (p.program s u hd)) = T.entry
  have hr := (congrArg (lines a) (orbit_target s u hd)).trans r.symm
  rw [place_entry F _ e a hc,z,picked_before s u T hd F h c,hr]
  rfl

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
