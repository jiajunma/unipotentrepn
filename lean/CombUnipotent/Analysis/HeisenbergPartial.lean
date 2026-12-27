import CombUnipotent.Analysis.HeisenbergQuarter
import CombUnipotent.Analysis.HeisenbergShear

/-! # A partial positive Fourier transform, up to a scalar of modulus one -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Partial

variable (s : Fin l → Prop) [DecidablePred s]

def mask : Coord l := fun i ↦ if s i then 1 else 0

/-- Three symplectic shears on the chosen axes, with the middle shear
realized in Fourier coordinates. -/
def rot : Implementer l :=
  let S := Shear.lift (mask s)
  let J := Fourier.liftQuarter l
  (((S.trans J).trans S).trans J.undo).trans S

theorem rot_q (a : Point l) (i : Fin l) :
    ((rot s).sym a).q i = if s i then a.p i else a.q i := by
  change (a.q - mask s * (-(a.p-mask s*a.q))) i = _
  by_cases h : s i <;> simp [mask,h]

theorem rot_p (a : Point l) (i : Fin l) :
    ((rot s).sym a).p i = if s i then -a.q i else a.p i := by
  change (-(-(a.p-mask s*a.q))-mask s*(a.q-mask s*(-(a.p-mask s*a.q)))) i = _
  by_cases h : s i <;> simp [mask,h]

theorem rot_z (a : Point l) : ((rot s).sym a).z = a.z := rfl

theorem unitary : (rot s).UnitaryFrame := by
  intro v
  refine ⟨fun i ↦ if s i then 0 else v i,fun i ↦ if s i then v i else 0,?_,?_⟩
  all_goals
    intro t
    refine Point.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) rfl
  all_goals
    by_cases h : s i <;> simp [rot_p,rot_q,rayPoint,qline,pline,h]

/-- Reflection in the selected coordinates, implemented by a half turn. -/
def reflection := (rot s).trans (rot s)

theorem refl_q (a : Point l) (i : Fin l) :
    ((reflection s).sym a).q i = if s i then -a.q i else a.q i := by
  change ((rot s).sym ((rot s).sym a)).q i = _
  by_cases h : s i <;> simp [rot_q,rot_p,h]

theorem refl_p (a : Point l) (i : Fin l) :
    ((reflection s).sym a).p i = if s i then -a.p i else a.p i := by
  change ((rot s).sym ((rot s).sym a)).p i = _
  by_cases h : s i <;> simp [rot_q,rot_p,h]

end Partial

end BMSZ.Analysis.Heisenberg
