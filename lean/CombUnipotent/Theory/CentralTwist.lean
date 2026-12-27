import CombUnipotent.Theory.CentralSquare

/-! # A continuous self-intertwiner for the determinant twist -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.QuotientDual Filter Topology

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a : T.A}


open FinalTwist TypeAPacket

namespace Central.Parameters

variable {D : LocalData} {P : Parameters D S} (q : u.Regular a)


/-- Normalize the central operator, leaving the ambient representation
unchanged. -/
def involution (P : Parameters D S) (q : u.Regular a) :
    (T.rep s z a).V →L[ℂ] (T.rep s z a).V :=
  (P.χ P.F.w)⁻¹ • P.operator q

theorem twisted (A : Action P) (g : S.G) (x : (T.rep s z a).V) :
    u.action a g (P.involution q x) = det S g • P.involution q (u.action a g x) := by
  change u.action a g ((P.χ P.F.w)⁻¹ • P.operator q x) =
    det S g • (P.χ P.F.w)⁻¹ • P.operator q (u.action a g x)
  rw [map_smul,covariance q A]
  exact smul_comm _ _ _

variable [LocalAssumptions D]
    (hk : (P.ideal : Set S.R) ⊆ annihilator q.d) (hw : P.χ P.F.w ≠ 0)

include hk hw in
theorem twice : Function.Involutive (P.involution q) := by
  intro x
  change (P.χ P.F.w)⁻¹ • P.operator q ((P.χ P.F.w)⁻¹ • P.operator q x) = x
  rw [map_smul,square q hk,mul_smul,inv_smul_smul₀ hw,inv_smul_smul₀ hw]

def iso (hk : (P.ideal : Set S.R) ⊆ annihilator q.d) (hw : P.χ P.F.w ≠ 0) :
    (T.rep s z a).V ≃L[ℂ] (T.rep s z a).V where
  toFun := P.involution q
  invFun := P.involution q
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := twice q hk hw
  right_inv := twice q hk hw
  continuous_toFun := (P.involution q).continuous
  continuous_invFun := (P.involution q).continuous

include hk hw in
theorem implements (A : Action P) :
    ∃ f : (T.rep s z a).V ≃L[ℂ] (T.rep s z a).V, Function.Involutive f ∧
      ∀ (g : S.G) x, u.action a g (f x) = det S g • f (u.action a g x) :=
  ⟨iso q hk hw,twice q hk hw,twisted q A⟩

end Central.Parameters

end BMSZ.Theory
