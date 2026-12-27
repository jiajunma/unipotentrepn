import CombUnipotent.Cartans.RealMatrixEvenNormalizer

/-! # Intrinsic matrix conjugacy of the complete type D character families -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines RealTorus
open CartanB (realIncl realIncl_injective)
open CartanB.Langlands (N Axis real_lines onTorus)
open CartanD.Langlands

variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]

def transports (M : Mat t s r A) (x y : SignedPerm (Axis t s r A)) : Prop :=
  ∀ i, M (onLines x i) (onLines y i) ≠ 0

omit [Fintype A] in
theorem transports_iff (g : N t s r A) (z : Diagonal t s r A)
    (x y : SignedPerm (Axis t s r A)) :
    transports (representative g z) x y ↔ y = realIncl g * x := by
  have he (i j : LinesOf t s r A) :
      representative g z i j ≠ 0 ↔ onLines (realIncl g) i = j := by
    simp [representative,matrix_apply,left_ne_zero_of_mul_eq_one (z.property.1 i)]
  simp only [transports,he]
  rw [← onLines_injective.eq_iff,map_mul]
  exact ⟨fun h ↦ (Equiv.ext h).symm,fun h i ↦ (DFunLike.congr_fun h i).symm⟩

theorem intertwines_iff (g : N t s r A) (z u v : Diagonal t s r A) :
    representative g z * Matrix.diagonal u.val = Matrix.diagonal v.val * representative g z ↔
      v = onTorus g u := by
  rw [representative,intertwine_iff z.property.1]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ h ▸ rfl⟩

variable {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

/-- One matrix transports the two weight bases, and transports every
character at every point of the real Cartan. -/
def carries (M : Mat t s r A) (x y : Parameter e o) : Prop :=
  transports M (Merge t s r A x.chart) (Merge t s r A y.chart) ∧
    ∀ ν (u v : Diagonal t s r A), M * Matrix.diagonal u.val = Matrix.diagonal v.val * M →
      y.family.atWeight ν u = x.family.atWeight ν v

theorem carries_iff (g : N t s r A) (z : Diagonal t s r A) (x y : Parameter e o) :
    carries (representative g z) x y ↔ Conjugate g x y := by
  have hm : Function.Injective (Merge t s r A) := by
    intro a b h
    have hh := congrArg (rename (merge t s r A)) h
    change rename (merge t s r A).symm.symm (rename (merge t s r A).symm a) =
      rename (merge t s r A).symm.symm (rename (merge t s r A).symm b) at hh
    rwa [rename_symm,rename_symm] at hh
  rw [carries,transports_iff,← merge_incl,← map_mul,hm.eq_iff,Conjugate]
  apply and_congr_right
  intro _
  exact ⟨fun h ν ↦ MonoidHom.ext fun u ↦ h ν u _ ((intertwines_iff g z u _).mpr rfl),
    fun h ν u v hv ↦ by rw [h,(intertwines_iff g z u v).mp hv]; rfl⟩

theorem matrix_conjugacy (x y : Parameter e o) :
    point x = point y ↔
    ∃ M : Mat t s r A, orthogonal M ∧ Normalizes M ∧ carries M y x := by
  rw [same]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨_,representative_orthogonal g 1,representative_normalizes g 1,
      (carries_iff g 1 _ _).mpr hg⟩
  · rintro ⟨M,ho,hn,hc⟩
    obtain ⟨⟨g,z⟩,rfl,_⟩ := (normalizer M).mp ⟨ho,hn⟩
    exact ⟨g,(carries_iff g z _ _).mp hc⟩

theorem special_conjugacy (x y : Parameter e o) :
    point x = point y ∧ parity x.chart = parity y.chart ↔
    ∃ M : Mat t s r A, SpecialReal M ∧ Normalizes M ∧ carries M y x := by
  rw [proper_conjugacy]
  constructor
  · rintro ⟨g,hg⟩
    have ho := representative_orthogonal g.val 1
    exact ⟨_,⟨ho.1,(representative_det g.val 1).trans g.property,ho.2⟩,
      representative_normalizes g.val 1,(carries_iff g.val 1 _ _).mpr hg⟩
  · rintro ⟨M,⟨hb,hd,hj⟩,hn,hc⟩
    obtain ⟨⟨g,z⟩,rfl,_⟩ := (normalizer M).mp ⟨⟨hb,hj⟩,hn⟩
    exact ⟨⟨g,(representative_det g z).symm.trans hd⟩,(carries_iff g z _ _).mp hc⟩

theorem physical_fixed [Fintype B] [Fintype G] (x : Parameter e o) (u : Wreath.joint B G) :
    u.val • point x = point x ↔
    ∃ M : Mat t s r A, SpecialReal M ∧ Normalizes M ∧ carries M (u.val • x) x :=
  (fixed_proper x u).trans ((proper_conjugacy x (u.val • x)).symm.trans
    (special_conjugacy x _))

end BMSZ.Counting.RealMatrix.TypeDModel
