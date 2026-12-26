import CombUnipotent.Theory.Howe
import CombUnipotent.Theory.RealGroup
import CombUnipotent.Theory.IndexTwo

/-!
# The local ledger of external theorems

The sets specify the intended models. For example the Cartan formula
is asserted for the real groups in this scope, never for arbitrary
functions on arbitrary measure spaces. No global instance is provided.

Each field names a separate proposition. Use the accessors below in
applications. When a proof becomes available, delete the field and
replace the accessor's body. The applications retain their statements.
-/

namespace BMSZ
open Theory

structure LocalData where
  towers : Set Tower := ∅
  groups : Set RealGroup := ∅
  restrictions : Set IndexTwo := ∅

/-- Only external theorems. Recursion (3.16), cycle comparison, packet
membership and the combinatorial calculations are separate obligations. -/
class LocalAssumptions (D : LocalData) : Prop where
  howeCW : ∀ T ∈ D.towers, T.HoweCW
  howeDuality : ∀ T ∈ D.towers, T.HoweDuality
  howeMultiplicity : ∀ T ∈ D.towers, T.HoweMultiplicity
  cartan : ∀ R ∈ D.groups, R.CartanFormula
  jacobian : ∀ R ∈ D.groups, R.JacobianBound
  harishChandra : ∀ R ∈ D.groups, R.HarishChandra
  clifford : ∀ P ∈ D.restrictions, P.CliffordTheory

namespace Theory
variable {D : LocalData} [LocalAssumptions D]

theorem Tower.howeCW {T : Tower} (h : T ∈ D.towers) : T.HoweCW :=
  LocalAssumptions.howeCW T h

theorem Tower.howeDuality {T : Tower} (h : T ∈ D.towers) : T.HoweDuality :=
  LocalAssumptions.howeDuality T h

theorem Tower.howeMultiplicity {T : Tower} (h : T ∈ D.towers) : T.HoweMultiplicity :=
  LocalAssumptions.howeMultiplicity T h

theorem RealGroup.cartanFormula {R : RealGroup} (h : R ∈ D.groups) : R.CartanFormula :=
  LocalAssumptions.cartan R h

theorem RealGroup.jacobianBound {R : RealGroup} (h : R ∈ D.groups) : R.JacobianBound :=
  LocalAssumptions.jacobian R h

theorem RealGroup.harishChandra {R : RealGroup} (h : R ∈ D.groups) : R.HarishChandra :=
  LocalAssumptions.harishChandra R h

theorem IndexTwo.clifford {P : IndexTwo} (h : P ∈ D.restrictions) : P.CliffordTheory :=
  LocalAssumptions.clifford P h

end Theory
end BMSZ
