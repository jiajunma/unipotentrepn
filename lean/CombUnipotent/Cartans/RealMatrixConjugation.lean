import CombUnipotent.Cartans.RealMatrixNormalizer
import CombUnipotent.Cartans.RealParameterBConjugacy

/-! # Agreement of matrix conjugacy with the action on the entire character family -/

noncomputable section

namespace BMSZ.Counting.RealMatrix
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus Lines CartanB CartanB.Langlands
variable {t s r : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]
  {e : B ⊕ G ≃ Axis t s r A} {d : ChoiceOfRoots t s r A}

/-- A change of charts through the action on each paired weight line. -/
def transports (M : Odd (LinesOf t s r A)) (x y : SignedPerm (Axis t s r A)) : Prop :=
  ∀ i, M (inl (onLines x i)) (inl (onLines y i)) ≠ 0

theorem transports_iff (g : N t s r A) (z : Diagonal t s r A)
    (x y : SignedPerm (Axis t s r A)) :
    transports (representative g z) x y ↔ y = realIncl g * x := by
  have he (i j : LinesOf t s r A) :
      representative g z (inl i) (inl j) ≠ 0 ↔ onLines (realIncl g) i = j := by
    change matrix _ z.val i j ≠ 0 ↔ _
    simp [matrix_apply,left_ne_zero_of_mul_eq_one (z.property.1 i)]
  simp only [transports,he]
  rw [← onLines_injective.eq_iff,map_mul]
  exact ⟨fun h ↦ (Equiv.ext h).symm,fun h i ↦ (DFunLike.congr_fun h i).symm⟩

attribute [local instance] oddDecidable

def intertwines (M : Odd (LinesOf t s r A)) (z w : Diagonal t s r A) : Prop :=
  M * Matrix.diagonal (extend z.val) = Matrix.diagonal (extend w.val) * M

theorem intertwines_iff (g : N t s r A) (z u v : Diagonal t s r A) :
    intertwines (representative g z) u v ↔ v = onTorus g u := by
  rw [intertwines,representative,← augment_diag u.val,← augment_diag v.val,augment_mul,
    augment_mul,mul_one,one_mul,augment_eq,eq_self,and_true,intertwine_iff z.property.1]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ h ▸ rfl⟩

/-- Real special orthogonal conjugacy requires compatibility with the
same matrix on the weight lines and on every torus value of every weight. -/
def related (ε : ℂ) (x y : Parameter e d) : Prop :=
  ∃ M : Odd (LinesOf t s r A), special ε M ∧ normalizes M ∧ transports M x.chart y.chart ∧
    ∀ ν u v, intertwines M u v → y.family.atWeight ν u = x.family.atWeight ν v

theorem related_iff (ε : ℂ) (x y : Parameter e d) :
    related ε x y ↔ ∃ g, Conjugate g x y := by
  constructor
  · rintro ⟨M,hs,hn,hchart,hchar⟩
    obtain ⟨⟨g,z⟩,rfl,_⟩ := (odd_normalizer ε M).mp ⟨hs,hn⟩
    refine ⟨g,(transports_iff g z _ _).mp hchart,fun ν ↦ MonoidHom.ext fun u ↦ ?_⟩
    exact hchar ν u _ (torus_action g z u)
  · rintro ⟨g,hchart,hchar⟩
    refine ⟨representative g 1,representative_special ε g 1,representative_normalizes g 1,
      (transports_iff g 1 _ _).mpr hchart,fun ν u v hv ↦ ?_⟩
    rw [hchar,(intertwines_iff g 1 u v).mp hv]
    rfl

theorem matrix_conjugacy (ε : ℂ) (hd : Covariant d) (x y : Parameter e d) :
    point x = point y ↔ related ε y x :=
  (same hd x y).trans (related_iff ε y x).symm

end BMSZ.Counting.RealMatrix
