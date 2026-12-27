import CombUnipotent.Analysis.HeisenbergAction

/-! # Eliminating the scalar cocycle by a real symmetry and deformation -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Canonical
open Siegel

namespace Action

variable {G : Type*} [Group G] [TopologicalSpace G] (F : Action G l)

/-- A real symmetry commuting with the classical motion and a deformation
of each element to a unitary frame. No condition on the scalar cocycle. -/
structure Reality where
  R : Implementer l
  unitary : R.UnitaryFrame
  commute : ∀ g a, Implementer.flipP l (R.sym ((F.e g).point a)) =
    (F.e g).point (Implementer.flipP l (R.sym a))
  deform : ∀ g : G, ∃ p : ℝ → G, Continuous p ∧ p 1 = g ∧ (F.lift (p 0)).UnitaryFrame

variable {F} (D : F.Reality)

def productValue (F : Action G l) (g h : G) := ((F.lift h).trans (F.lift g)).value

include D
theorem product_real (g h : G) :
    (↑(F.productValue g h).re : ℂ) = F.productValue g h := by
  have hs (k : G) (u : Model l) : ((F.lift k).reflect D.R).op u = (F.lift k).op u :=
    (F.lift k).reflect_eq D.R D.unitary (F.pos k) (by
      intro a; rw [F.sym,F.sym]; exact D.commute k a) u
  apply Complex.conj_eq_iff_re.mp
  change star ((F.lift h).trans (F.lift g)).value = _
  rw [← Implementer.reflect_value _ D.R D.unitary,Implementer.value,
    Implementer.reflect_trans,hs,hs]
  rfl

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

theorem product_positive (g h : G) : ((F.lift h).trans (F.lift g)).Positive := by
  obtain ⟨p,hp,hg,h₀⟩ := D.deform g
  let r (t : ℝ) := (F.productValue (p t) h).re
  have hc : Continuous r := by
    simp only [r,productValue,Implementer.value,pairing_wave]
    exact Complex.continuous_re.comp
      (continuous_const.inner (wave_cont.comp ((F.strong _).comp hp)))
  have hpos : 0 < r 0 := by
    obtain ⟨b,hb,he⟩ := (F.lift h).pos_right (F.lift (p 0)) (F.pos _) (F.fixed _ h₀)
    simpa only [r,productValue,he,Complex.ofReal_re] using hb
  rw [← hg]
  refine ⟨r 1,?_,(product_real D _ _).symm⟩
  by_contra! hle
  obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 hc (show (0:ℝ) ∈ Set.Icc (r 1) (r 0)
    from ⟨hle,hpos.le⟩)
  apply F.nonzero (p t) h
  change F.productValue (p t) h = 0
  rw [← product_real D]
  exact congrArg Complex.ofReal ht |>.trans Complex.ofReal_zero

theorem lift_mul (g h : G) (u : Model l) :
    (F.lift (g*h)).op u = (F.lift g).op ((F.lift h).op u) :=
  (F.lift (g*h)).unique_pos _ (F.sym_mul g h) (F.pos _) (product_positive D g h) u

def oscillator (D : F.Reality) : Oscillator G l where
  atPoint := F.lift
  one := F.one_op
  mul := lift_mul D
  strong := F.strong

end Action

end Canonical

end BMSZ.Analysis.Heisenberg
