import CombUnipotent.Analysis.CompactVacuumDeterminant

/-! # The vacuum line of an arbitrary covariant oscillator -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}

variable {l : ℕ} [TopologicalSpace H] [TopologicalSpace G]
  {B : Oscillator (H × G) l} (D : DualPair A X B)
  {h h' : H} {g g' : G}


namespace Fock
include D

theorem unitary (hh : h ∈ Kernel.compact A.data.rep) (hg : g ∈ Kernel.compact X.data.rep) :
    (B.atPoint (h,g)).UnitaryFrame := by
  let a := pair D.howe (A.data.rep h) (X.data.rep g)
  have ha : a.val ∈ (A.space.howeSpace X.space D.howe).compactGroup :=
    A.space.howeAction_mem_compactGroup X.space D.howe hh hg
  let U := D.basis.rotation a ha
  intro v
  let x := U.symm (Symplectic.join v 0)
  have hx : U x = Symplectic.join v 0 := U.apply_symm_apply _
  have hs (y : Phase l) (z : ℝ) :
      (B.atPoint (h,g)).sym (point y z) = point (U y) z := D.implements (h,g) y z
  refine ⟨(point x 0).q,(point x 0).p,fun t ↦ ?_,fun t ↦ ?_⟩
  · change (B.atPoint (h,g)).sym (point (t • x) 0) = _
    rw [hs,map_smul,hx]
    apply Point.ext <;> simp [point,Symplectic.join,qline] <;> rfl
  · have ht : U (turn l x) = turn l (U x) := D.basis.commutes a ha x
    rw [← point_turn,hs,map_smul,ht,hx]
    apply Point.ext <;> simp [point,Symplectic.join,pline,turn] <;> rfl

theorem vacuum_line (hh : h ∈ Kernel.compact A.data.rep) (hg : g ∈ Kernel.compact X.data.rep) :
    (B.atPoint (h,g)).op (Vacuum.vector l) = B.vacuum (h,g) • Vacuum.vector l ∧
      ‖B.vacuum (h,g)‖ = 1 := by
  obtain ⟨ζ,hζ,he⟩ := (B.atPoint (h,g)).vacuum (unitary D hh hg)
  have hz : B.vacuum (h,g) = ζ := by
    rw [Oscillator.vacuum_eq,he,pairing_wave,map_smul,inner_smul_right,← pairing_wave,
      Heisenberg.unit,mul_one]
  exact hz.symm ▸ (show (B.atPoint (h,g)).op (Vacuum.vector l) = ζ • Vacuum.vector l ∧ ‖ζ‖ = 1
    from ⟨he,hζ⟩)

theorem vacuum_mul (hh : h ∈ Kernel.compact A.data.rep) (hg : g ∈ Kernel.compact X.data.rep)
    (hh' : h' ∈ Kernel.compact A.data.rep) (hg' : g' ∈ Kernel.compact X.data.rep) :
    B.vacuum (h*h',g*g') = B.vacuum (h,g) * B.vacuum (h',g') := by
  rw [show (h*h',g*g') = (h,g)*(h',g') from rfl,Oscillator.vacuum_eq,B.mul,
    (vacuum_line D hh' hg').1,map_smul,(vacuum_line D hh hg).1,smul_smul,pairing_wave,
    map_smul,inner_smul_right,← pairing_wave,Heisenberg.unit,mul_one,mul_comm]

theorem vacuum_product (hh : h ∈ Kernel.compact A.data.rep) (hg : g ∈ Kernel.compact X.data.rep) :
    B.vacuum (h,g) = B.vacuum (h,1) * B.vacuum (1,g) := by
  simpa using vacuum_mul D hh (Kernel.compact _).one_mem (Kernel.compact _).one_mem hg

omit D in
theorem vacuum_one (B : Oscillator (H × G) l) : B.vacuum (1,1) = 1 := by
  rw [Oscillator.vacuum_eq,show ((1:H),(1:G)) = 1 from rfl,B.one,Heisenberg.unit]

end Fock
end BMSZ.Analysis.Symplectic.Two
