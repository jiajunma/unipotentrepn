import CombUnipotent.Analysis.IntegralCycleFamilyPresentation

/-! # The smooth conjugate witness at the original exponent -/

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

open BMSZ.Analysis.Positive

/-- Complex conjugate of a smooth space, with its original topology. -/
def Bar (E : Type) := E

namespace Bar

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

instance [AddCommGroup V] : AddCommGroup (Bar V) := ‹AddCommGroup V›
instance [TopologicalSpace V] : TopologicalSpace (Bar V) := ‹TopologicalSpace V›
instance : Module ℂ (Bar E) := Module.compHom E (starRingEnd ℂ)
instance [IsTopologicalAddGroup E] : IsTopologicalAddGroup (Bar E) :=
  ‹IsTopologicalAddGroup E›
instance [T2Space E] : T2Space (Bar E) := ‹T2Space E›
instance [FirstCountableTopology E] : FirstCountableTopology (Bar E) :=
  ‹FirstCountableTopology E›

def toBar : E →L⋆[ℂ] Bar E where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' z x := by
    change z • x = star (star z) • x
    rw [star_star]
  cont := continuous_id

def ofBar : Bar E →L⋆[ℂ] E where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id

instance [PolynormableSpace ℂ E] : PolynormableSpace ℂ (Bar E) :=
  Topology.IsInducing.polynormableSpace (f := (ofBar (E := E)).toLinearMap)
    (Topology.IsInducing.id (X := E))

theorem onto : Function.Surjective (toBar (E := E)) := fun x ↦ ⟨ofBar x,rfl⟩

variable {A : Stage} (X : Smooth A)

def action (g : A.G) : Bar X.E →L[ℂ] Bar X.E :=
  toBar.comp ((X.π g).comp ofBar)

variable {X} (b : Witness X)

def compare : Bar X.E →L[ℂ] b.U := b.conjugation.comp ofBar

def pair : Pairing X.E (Bar X.E) := b.pair.compl₂ (compare b).toLinearMap

theorem paired : QuotientDual.Paired (⇑X.π) (action X) (pair b) where
  continuous := b.paired.continuous.comp (continuous_fst.prodMk
    ((compare b).continuous.comp continuous_snd))
  left x h := by
    by_contra hx
    have hp := b.form.positive x hx
    change 0 < (pair b x (toBar x)).re at hp
    rw [h] at hp
    exact lt_irrefl (0 : ℝ) hp
  right y h := by
    have he : ofBar y = 0 := by
      by_contra hy
      have hp := b.form.positive (ofBar y) hy
      change 0 < (pair b (ofBar y) y).re at hp
      rw [h] at hp
      exact lt_irrefl (0 : ℝ) hp
    exact he
  adjoint g x y := by
    have he := b.form.invariant g (ofBar y) (X.π g⁻¹ x)
    have h : X.π g (X.π g⁻¹ x) = x := by
      change (X.π g * X.π g⁻¹) x = x
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [h] at he
    exact he

theorem bounded : QuotientDual.Bounded A.native.geometry A.sig.kind.mult A.order
    A.native.profile X.π (pair b) := by
  obtain ⟨Φ,p,q,h₁,h₂,hp,hq,h⟩ := b.bound
  exact ⟨Φ,p,q.comp (compare b).toLinearMap,h₁,h₂,hp,hq.comp (compare b).continuous,
    fun g x y ↦ h g x (compare b y)⟩

/-- Replace any witness by the conjugate smooth space. Pulling back the
second seminorm leaves the exponent and the group majorant unchanged. -/
def witness : Witness X where
  U := Bar X.E
  dual := action X
  pair := pair b
  paired := paired b
  conjugation := toBar
  dense := onto.denseRange
  form := b.form
  bound := bounded b

theorem complete (r : Result X) : @CompleteSpace (witness b).U
    (IsTopologicalAddGroup.rightUniformSpace _) := r.complete

end Bar

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
