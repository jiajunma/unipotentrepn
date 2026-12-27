import CombUnipotent.Theory.CentralOperator

/-! # The infinitesimal Pfaffian implements determinant on a packet member -/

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

def operator (P : Parameters D S) (q : u.Regular a) :
    (T.rep s z a).V →L[ℂ] (T.rep s z a).V :=
  ⟨q.d P.F.w.val,q.continuous _⟩

theorem square [LocalAssumptions D] (hk : (P.ideal : Set S.R) ⊆ annihilator q.d)
    (x : (T.rep s z a).V) :
    P.operator q (P.operator q x) = (P.χ P.F.w * P.χ P.F.w) • x := by
  obtain ⟨z,hz⟩ := P.F.square
  have he := hk (P.central z) x
  rw [← P.input,← P.eval,hz,Subalgebra.coe_mul,map_sub,map_mul,map_mul,AlgHom.commutes,
    LinearMap.sub_apply,sub_eq_zero] at he
  exact he

theorem covariance (A : Action P) (g : S.G) (x : (T.rep s z a).V) :
    u.action a g (P.operator q x) = det S g • P.operator q (u.action a g x) := by
  have := q.poly
  have : SeparatingDual ℂ (T.rep s z a).V := Analysis.SectionTen.Moment.separating
  have he := (A.adj g).intertwine q.derived P.F.w.val x
  rw [A.pfaffian,map_smul,LinearMap.smul_apply] at he
  exact he

end Central.Parameters

end BMSZ.Theory
