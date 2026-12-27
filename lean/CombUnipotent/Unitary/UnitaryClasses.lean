import CombUnipotent.Unitary.FixedMoments
import CombUnipotent.Unitary.TowerPath

/-! # Quotient by unitary conjugacy and the painting equivalence -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

open BMSZ.TypeA.Induction.Isometry

structure Representative (Q : Hermitian V) (μ : YoungDiagram) where
  op : Module.End ℂ V
  self : Adjoint Q op
  shape : HasColumns op μ.colLens

namespace Representative
variable {μ : YoungDiagram}

/-- Actual equivalence under linear isometries of the fixed form. -/
def conjugacy (Q : Hermitian V) (μ : YoungDiagram) : Setoid (Representative Q μ) where
  r x y := Related Q Q x.op y.op
  iseqv := by
    constructor
    · exact fun x ↦ ⟨LinearEquiv.refl ℂ _,fun _ _ ↦ rfl,fun _ ↦ rfl⟩
    · rintro x y ⟨e,h,he⟩
      refine ⟨e.symm,h.symm,fun v ↦ ?_⟩
      apply e.injective
      rw [← he,e.apply_symm_apply,e.apply_symm_apply]
    · rintro x y z ⟨e,h,he⟩ ⟨f,k,hf⟩
      exact ⟨e.trans f,h.trans k,fun v ↦ (hf _).trans (congrArg f (he v))⟩

abbrev Orbits (Q : Hermitian V) (μ : YoungDiagram) := Quotient (conjugacy Q μ)

def orbit (x : Representative Q μ) : Orbits Q μ := Quotient.mk _ x

variable [FiniteDimensional ℂ V]

def label (x : Representative Q μ) : SignFixed μ (Q.indices ⊤) :=
  ⟨⟨x.self.read μ.colLens.length,x.self.shape x.shape⟩,read_signature x.self x.shape⟩

theorem relation (x y : Representative Q μ) :
    Related Q Q x.op y.op ↔ x.label = y.label := by
  rw [classified x.self y.self x.shape y.shape]
  exact ⟨fun he ↦ Subtype.ext (Subtype.ext he),
    fun he ↦ congrArg (fun o : SignFixed μ (Q.indices ⊤) ↦ o.val.val) he⟩

def read : Orbits Q μ → SignFixed μ (Q.indices ⊤) :=
  Quotient.lift label (fun x y ↦ (relation x y).mp)

theorem read_orbit (x : Representative Q μ) : read x.orbit = x.label := rfl

theorem bijective (h : Regular Q) (μ : YoungDiagram) :
    Function.Bijective (read (Q := Q) (μ := μ)) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => exact fun he ↦ Quotient.sound ((relation x y).mpr he)
  · intro o
    obtain ⟨T,X,ht,he⟩ := Isometry.realize Q h o.val.property o.property
    exact ⟨orbit ⟨T,X,ht⟩,Subtype.ext (Subtype.ext he)⟩

def classifyOrbits (h : Regular Q) (μ : YoungDiagram) : Orbits Q μ ≃ SignFixed μ (Q.indices ⊤) :=
  Equiv.ofBijective read (bijective h μ)

def fromPaintings (h : Regular Q) (μ : YoungDiagram) : UnitFixed μ (Q.indices ⊤) ≃ Orbits Q μ :=
  (unitaryFixedEquiv μ _).trans (classifyOrbits h μ).symm

theorem graph (h : Regular Q) {cv : Bool} (hg : TypeA.Good cv μ.colLens)
    (u : UnitFixed μ (Q.indices ⊤)) (x : Representative Q μ) :
    Path true ⟨μ,cv,u.val,hg⟩ x.label.val.val ↔ fromPaintings h μ u = x.orbit := by
  rw [corrected_graph hg u x.label]
  let e := classifyOrbits h μ
  let v := unitaryFixedEquiv μ _ u
  change v = e x.orbit ↔ e.symm v = x.orbit
  rw [Equiv.symm_apply_eq]

end Representative

end BMSZ.TypeA.Induction
