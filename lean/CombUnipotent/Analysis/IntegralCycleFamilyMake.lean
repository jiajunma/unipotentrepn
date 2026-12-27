import CombUnipotent.Analysis.IntegralCycleFamilyChoice

/-! # The chosen quotient as an actual row of (3.16) -/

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

variable {S A : Stage} {x : ℕ} {xs : DualPart} {p : Paint (x :: xs)}
  (s : p.Realizes S) (u : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
  {U R : ClassicalGroup} (F : ClassicalGroup.Family A.toClassicalGroup U R S.sig.kind
    (p.program s u hd).orbit A.signs)

/-- Only the negative-grade character on the compact subgroup has to
be specified when the final twist is present. -/
structure Last (p : Paint (x :: xs)) (S : Stage) where
  χ : UnitaryCharacter S.G
  off : p.after = false → χ = UnitaryCharacter.trivial S.G
  on : p.after = true → ∀ k : S.native.K, χ.val k = S.negativeDet k

variable (L : Last p S)

include s u hd in
theorem Last.square (g : S.G) : L.χ.val g * L.χ.val g = 1 := by
  cases e : p.after
  · rw [L.off e]
    exact one_mul _
  change (L.χ.val * L.χ.val) g = 1
  apply Kernel.determines_of_surjective _ S.onto
  intro k hk
  have ho := (p.program s u hd).post ((p.twists s u hd).2.trans e)
  have h : L.χ.val k = Characters.restriction S ⟨k,hk⟩ 0 1 :=
    (L.on e ⟨k,hk⟩).trans (Characters.native_grade S _).symm
  rw [MonoidHom.mul_apply,h]
  exact Characters.native_square S ho _ _ _

include s u hd in
theorem Last.metaplectic (h : S.sig.kind = .M) : L.χ.val = 1 := by
  have ho : p.after = false := Bool.eq_false_iff.mpr fun e ↦ by
    have ha := (p.program s u hd).post ((p.twists s u hd).2.trans e)
    simp [h] at ha
  rw [L.off ho]
  rfl

abbrev incoming : UnitaryCharacter A.G := F.γ (picked (p.program s u hd))

theorem incoming_mp (h : AmbientTests F) (e : A.sig.kind = .M) :
    (incoming s u hd F).val = 1 := by
  have hb : (picked (p.program s u hd)).val.2 = false := Bool.eq_false_iff.mpr fun z ↦ by
    have ht := (p.program s u hd).pre z
    rw [(s.successor u).dual] at e
    rcases ht with ht|ht <;> simp [ht,Kind.dual] at e
  rw [incoming,unswitched F _ h hb]
  rfl

variable (X : Smooth A) (h : AmbientTests F)
  (e : F.S (picked (p.program s u hd)) = S.toClassicalGroup)

/-- The classical differential action on the full quotient. -/
structure Differential (b : First S.toClassicalGroup A.toClassicalGroup)
    (χ : UnitaryCharacter A.G) (X : Smooth A) where
  d : S.R →ₐ[ℂ] Module.End ℂ (LiftSpace b.Ω (χ.twist X.π))
  compat : InductionStep.Compatible S.dirs (Symplectic.full b.Ω (χ.twist X.π)) d

variable (D : Differential (S := S) (place F _ e) (incoming s u hd F) X)

/-- Use the oscillator of the prescribed summand itself. -/
def make (h : AmbientTests F) (L : Last p S) :
    InductionStep.Theta S X x where
  descent := s.successor u
  before := incoming s u hd F
  after := L.χ
  before_sq g := by
    rw [incoming,character_at F _ h]
    exact choice_square _ _ _
  after_sq := Last.square s u hd L
  before_mp := incoming_mp s u hd F h
  after_mp := Last.metaplectic s u hd L
  l := (place F _ e).l
  Ω := (place F _ e).Ω
  pair := (place F _ e).pair
  normalized := (place F _ e).normalized
  d := D.d
  compat := D.compat

theorem make_characters :
    (make s u hd F X e D h L).Characters p where
  before_one z := unswitched F _ h ((picked_bit s u hd).trans z)
  after_one := L.off
  before_det z g := by
    change (F.γ (picked (p.program s u hd))).val g = _
    rw [character_at F _ h,picked_bit s u hd,z]
    rfl
  after_det := L.on

theorem make_selected (hc : FixedReadings F) (a : S.toClassicalGroup.CoverData)
    (r : S.cycles = lines a (orbit p)) :
    (make s u hd F X e D h L).Selected (p.program s u hd) F :=
  selected s u a _ hd F h hc (make_characters s u hd F L X h e D) r e rfl

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
