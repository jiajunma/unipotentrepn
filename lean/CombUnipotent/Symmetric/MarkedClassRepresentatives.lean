import CombUnipotent.Symmetric.MarkedIrrepDifferential
import CombUnipotent.Symmetric.MarkedIrrepCoordinates

/-! # Tensor products, differentials and scalar actions on irreducible classes -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.FiniteIrrep
attribute [local instance 100] LieRing.ofAssociativeRing

theorem representative_character {G : Type} [Group G] [IsMulCommutative G] (p : IrrepClasses G)
    (P : FiniteIrrep G) (h : P.classOf = p) :
    P.character = characterEquiv G p := by
  rw [← h]
  rfl

theorem all_tensor_iff {G : Type} [Group G] [IsMulCommutative G] (p q : IrrepClasses G)
    (χ : G →* ℂ) :
    (∀ P Q : FiniteIrrep G, P.classOf = p → Q.classOf = q → Nonempty ((P.act.tprod (characterLine χ)).Equiv Q.act)) ↔ characterEquiv G q = characterEquiv G p * χ := by
  constructor
  · intro h
    have htw : q.out.character = p.out.character * χ :=
      (p.out.class_twist χ q.out).mp
        (h p.out q.out (Quotient.out_eq p) (Quotient.out_eq q))
    have hp : characterEquiv G p = p.out.character := by
      calc
        characterEquiv G p = characterEquiv G p.out.classOf :=
          congrArg (characterEquiv G) (Quotient.out_eq p).symm
        _ = p.out.character := rfl
    have hq : characterEquiv G q = q.out.character := by
      calc
        characterEquiv G q = characterEquiv G q.out.classOf :=
          congrArg (characterEquiv G) (Quotient.out_eq q).symm
        _ = q.out.character := rfl
    rw [hp, hq]
    exact htw
  · intro h P Q hp hq
    apply (P.class_twist χ Q).mpr
    have hP : P.character = characterEquiv G p := by
      calc
        P.character = characterEquiv G P.classOf := rfl
        _ = characterEquiv G p := congrArg (characterEquiv G) hp
    have hQ : Q.character = characterEquiv G q := by
      calc
        Q.character = characterEquiv G Q.classOf := rfl
        _ = characterEquiv G q := congrArg (characterEquiv G) hq
    rw [hQ, hP]
    exact h

theorem all_values_iff {G : Type} [Group G] [IsMulCommutative G] (p : IrrepClasses G) (z : G)
    (c : ℂ) :
    (∀ P : FiniteIrrep G, P.classOf = p → ∀ v, P.act z v = c • v) ↔ characterEquiv G p z = c := by
  constructor
  · intro h
    have hp : p.out.classOf = p := Quotient.out_eq p
    have hc : p.out.character z = c :=
      (p.out.character_at z c).mpr (h p.out hp)
    rw [← hp]
    exact hc
  · intro hc P hp
    apply (P.character_at z c).mp
    change characterEquiv G P.classOf z = c
    rw [hp]
    exact hc

theorem all_coefficients_iff {G : Type} [Group G] [IsMulCommutative G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] {n : ℕ} {x : Marked n} {u : Bool} (B : Basis (Fin n) ℂ V)
    (e : x.motions u → G) (d : Dual ℂ (diagonalLie B)) (p : IrrepClasses G) :
    (∀ P : FiniteIrrep G, P.classOf = p → CoefficientDifferential B e P d) ↔ HasCartanDifferential B e (characterEquiv G p) d := by
  constructor
  · intro h
    have hP : CoefficientDifferential B e p.out d :=
      h p.out (Quotient.out_eq p)
    have hd : HasCartanDifferential B e p.out.character d :=
      (coefficient_differential_iff B e p.out d).mp hP
    have hchar : characterEquiv G p = p.out.character :=
      (congrArg (characterEquiv G) (Quotient.out_eq p)).symm
    rw [hchar]
    exact hd
  · intro h P hp
    apply (coefficient_differential_iff B e P d).mpr
    rw [← hp] at h
    exact h

theorem transport_translation_iff {G H : Type} [Group G] [Group H] (f : H ≃* G) (χ ψ ξ : G →* ℂ) :
    ψ = χ * ξ ↔ transport f ψ = transport f χ * transport f ξ := by
  have hm : transport f (χ * ξ) = transport f χ * transport f ξ := by
    apply MonoidHom.ext
    intro g
    rfl
  rw [← hm]
  exact (transport f).injective.eq_iff.symm

theorem transport_derivative_iff {G H : Type} [Group G] [Group H] (f : H ≃* G) {V : Type*}
    [AddCommGroup V] [Module ℂ V] {n : ℕ} {x : Marked n} {u : Bool} (B : Basis (Fin n) ℂ V)
    (e : x.motions u → G) (d : Dual ℂ (diagonalLie B)) (χ : G →* ℂ) :
    HasCartanDifferential B e χ d ↔ HasCartanDifferential B (fun v ↦ f.symm (e v)) (transport f χ) d := by
  have key (g : G) : (transport f χ) (f.symm g) = χ g := by
    change χ (f (f.symm g)) = χ g
    rw [f.apply_symm_apply]
  unfold HasCartanDifferential
  apply forall_congr'
  intro v
  simp only [key]

theorem transport_value_iff {G H : Type} [Group G] [Group H] (f : H ≃* G) (χ : G →* ℂ) (z : G)
    (c : ℂ) :
    χ z = c ↔ transport f χ (f.symm z) = c := by
  change χ z = c ↔ χ (f (f.symm z)) = c
  rw [f.apply_symm_apply]

theorem ordinary_class_value {G : Type} [Group G] [IsMulCommutative G] (p : IrrepClasses G) :
    characterEquiv G p 1 = 1 := by exact map_one (characterEquiv G p)

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
