import CombUnipotent.Symmetric.MarkedTopFamilyRead

/-! # Tensor, differential and scalar conditions on simple topological actions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Theory FiniteIrrep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
  {A A' : Set (Action G)} (h : ClassConditions A)
  {n : ℕ} {x : Marked n} {u : Bool} {V : Type} [AddCommGroup V] [Module ℂ V]
  (B : Basis (Fin n) ℂ V) (e : x.motions u → G)
  (T : (Fin n → ℤ) → G →* ℂ) (d : (Fin n → ℤ) → Dual ℂ (diagonalLie B))
  (z : G) (c : ℂ)

def underlyingFamily (h : ClassConditions A) (P : (Fin n → ℤ) → simpleClasses A) :
    (Fin n → ℤ) → IrrepClasses G :=
  fun ν ↦ (continuousClassEquiv h (P ν)).val

/-- Each simple object is tested through its actual finite-dimensional action. -/
def TopFamily (h : ClassConditions A) (P : (Fin n → ℤ) → simpleClasses A) : Prop :=
  ClassFamily B e T d z c (underlyingFamily h P)

/-- One may choose arbitrary simple representatives at each index. -/
theorem topFamily_iff (P : (Fin n → ℤ) → simpleClasses A)
    (X : (Fin n → ℤ) → SimpleObject A) (hp : ∀ ν, topClass (X ν) = P ν) :
    TopFamily B e T d z c h P ↔
      let Y := fun ν ↦
        letI := h.finite (X ν)
        ofSimple (X ν).val (X ν).property.2
      (∀ ν β, Nonempty (((Y ν).act.tprod (characterLine (T β))).Equiv (Y (ν + β)).act)) ∧
      (∀ ν, CoefficientDifferential B e (Y ν) (d ν)) ∧
      ∀ ν v, (X ν).val.act z v = c • v := by
  let Y := fun ν ↦
    letI := h.finite (X ν)
    ofSimple (X ν).val (X ν).property.2
  have hY (ν) : (Y ν).classOf = underlyingFamily h P ν :=
    underlying_representative h (P ν) (X ν) (hp ν)
  exact and_congr
    (forall_congr' fun ν ↦ forall_congr' fun β ↦
      classTensor_iff (Y ν) (Y (ν + β)) (hY ν) (hY (ν + β)) (T β))
    (and_congr
      (forall_congr' fun ν ↦ classDerivative_iff B e (Y ν) (hY ν) (d ν))
      (forall_congr' fun ν ↦ classValue_iff (Y ν) (hY ν) z c))

theorem underlyingFamily_injective :
    Function.Injective (underlyingFamily (n := n) h) := by
  intro P Q hPQ
  exact funext fun ν ↦ underlying_injective h _ _ (congrFun hPQ ν)

theorem topFamily_include_iff (h' : ClassConditions A') (j : A ⊆ A')
    (P : (Fin n → ℤ) → simpleClasses A) :
    TopFamily B e T d z c h' (fun ν ↦ includeClasses j (P ν)) ↔
      TopFamily B e T d z c h P := by
  unfold TopFamily underlyingFamily
  rw [underlying_include h h' j P]

end BMSZ.Counting.Symmetric.Marked.Cartan
