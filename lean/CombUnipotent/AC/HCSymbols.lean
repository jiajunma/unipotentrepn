import CombUnipotent.AC.HCInduced
import CombUnipotent.AC.MixedClass

/-! # The actual arrows on polynomial symbols -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Polarized Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
variable [FiniteDimensional ℂ V]
  (e : Sequence M N R) {F : Layers V Y} (hF : Good F N.K)
  (ha : ∀ u, F.act u = N.D (direction Q u))

/-- The canonical exact maps, linear for every polynomial in the trace
coordinates and equivariant on the full compact group. -/
def Sequence.symbols (hF : Good F N.K) (ha : ∀ u, F.act u = N.D (direction Q u)) :
    Seq (S := Poly V) (e.good_pull hF ha).graded hF.graded (e.good_push hF ha).graded where
  j := (e.pull_maps ha).induced
  q := (e.push_maps ha).induced
  inj := inverse_injective F e.j _ e.inj (e.left_acts ha)
  onto := F.onto_image e.p _ (e.right_acts ha)
  exact := strict_exact F e.j _ e.inj (e.left_acts ha) e.p _ (e.right_acts ha) e.exact
  left := equivariant _ _ _ e.left.compact
  right := equivariant _ _ _ e.right.compact

theorem Sequence.left_symbols (x : (e.pull ha).sections) :
    (e.symbols hF ha).j ((e.pull ha).lower.mkQ x) =
      F.lower.mkQ ((e.pull_maps ha).sections x) := rfl

theorem Sequence.right_symbols (y : F.sections) :
    (e.symbols hF ha).q (F.lower.mkQ y) =
      (e.push ha).lower.mkQ ((e.push_maps ha).sections y) := rfl

variable {xs : DualPart}

/-- The graded assertion uses no finiteness assumption on composition
series and no comparison with the enveloping algebra. -/
theorem Sequence.cycles (hp : ∃ n, power F.Gr (output Q xs) n = ⊥) :
    let C := Mixed.classes s xs
    C.valid (e.good_pull hF ha).graded ∧ C.valid (e.good_push hF ha).graded ∧
    C.valid hF.graded ∧ C.value hF.graded =
      C.value (e.good_pull hF ha).graded + C.value (e.good_push hF ha).graded := by
  have hv := Mixed.valid_graded N hF ha hp
  let S := e.symbols hF ha
  obtain ⟨hx,hz,he⟩ := (Mixed.classes s xs).short S.j S.q S.inj S.onto S.exact S.left S.right hv
  exact ⟨hx,hz,hv,he⟩

end BMSZ.AC.HC
