import CombUnipotent.Symmetric.MarkedTopFamilyObjects

/-! # No extra family restriction when the differential forces continuity -/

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

def AutomaticContinuity : Prop :=
  ∀ ν χ, HasCartanDifferential B e χ (d ν) → Continuous χ

variable (hc : AutomaticContinuity B e d)

def topLift (h : ClassConditions A) (hc : AutomaticContinuity B e d)
    (Γ : {Γ // ClassFamily B e T d z c Γ}) (ν : Fin n → ℤ) : simpleClasses A :=
  (continuousClassEquiv h).symm
    ⟨Γ.val ν,
      hc ν _ (((classFamily_iff B e T d z c Γ.val).mp Γ.property).2.1 ν)⟩

include hc in
theorem topLift_read (Γ : {Γ // ClassFamily B e T d z c Γ}) :
    underlyingFamily h (topLift B e T d z c h hc Γ) = Γ.val :=
  funext fun ν ↦ underlying_lift h (Γ.val ν)
    (hc ν _ (((classFamily_iff B e T d z c Γ.val).mp Γ.property).2.1 ν))

def topFamilyEquiv (h : ClassConditions A) (hc : AutomaticContinuity B e d) :
    {P // TopFamily B e T d z c h P} ≃ {Γ // ClassFamily B e T d z c Γ} where
  toFun P := ⟨underlyingFamily h P.val, P.property⟩
  invFun Γ := ⟨topLift B e T d z c h hc Γ, by
    unfold TopFamily
    rw [topLift_read h B e T d z c hc]
    exact Γ.property⟩
  left_inv P := Subtype.ext (underlyingFamily_injective h
    (topLift_read h B e T d z c hc ⟨underlyingFamily h P.val, P.property⟩))
  right_inv Γ := Subtype.ext (topLift_read h B e T d z c hc Γ)

include hc in
theorem topFamilyEquiv_apply (P : {P // TopFamily B e T d z c h P}) (ν : Fin n → ℤ) :
    (topFamilyEquiv B e T d z c h hc P).val ν = (continuousClassEquiv h (P.val ν)).val :=
  rfl

include hc in
theorem topFamilyEquiv_action (P : {P // TopFamily B e T d z c h P})
    (ν : Fin n → ℤ) (X : SimpleObject A) (hX : topClass X = P.val ν) (g : G) (v : X.val.V) :
    X.val.act g v =
      FiniteIrrep.characterEquiv G ((topFamilyEquiv B e T d z c h hc P).val ν) g • v :=
  underlying_action h (P.val ν) X hX g v

include hc in
theorem topFamilyEquiv_symm (Γ : {Γ // ClassFamily B e T d z c Γ}) (ν : Fin n → ℤ) :
    ((topFamilyEquiv B e T d z c h hc).symm Γ).val ν =
      topClass (A := A) ⟨lineAction (FiniteIrrep.characterEquiv G (Γ.val ν)),
        h.lines _
          (hc ν _ (((classFamily_iff B e T d z c Γ.val).mp Γ.property).2.1 ν)),
        lineAction_simple _⟩ :=
  rfl

include hc in
theorem topFamily_include (h' : ClassConditions A') (j : A ⊆ A')
    (P : {P // TopFamily B e T d z c h P}) :
    topFamilyEquiv B e T d z c h' hc
      ⟨fun ν ↦ includeClasses j (P.val ν),
        (topFamily_include_iff h B e T d z c h' j P.val).mpr P.property⟩ =
    topFamilyEquiv B e T d z c h hc P :=
  Subtype.ext (underlying_include h h' j P.val)

end BMSZ.Counting.Symmetric.Marked.Cartan
