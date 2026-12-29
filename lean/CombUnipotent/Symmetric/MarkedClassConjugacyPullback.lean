import CombUnipotent.Symmetric.MarkedClassConjugacyTests

/-! # Pullback of irreducible classes tested on arbitrary representatives -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open FiniteIrrep

variable {H K : Type} [Group H] [Group K] [IsMulCommutative H] [IsMulCommutative K]
  (e : H ≃* K) (p : IrrepClasses H) (q : IrrepClasses K)

/-- The isomorphism must hold for every choice of the two representatives. -/
def classTransport : Prop :=
  ∀ (P : FiniteIrrep H) (Q : FiniteIrrep K), P.classOf = p → Q.classOf = q →
    Nonempty (P.act.Equiv (Q.pull e).act)

theorem classTransport_iff :
    classTransport e p q ↔
      FiniteIrrep.characterEquiv H p = (FiniteIrrep.characterEquiv K q).comp e.toMonoidHom := by
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := pull_class_representatives e p q
    rw [← ha, ← hb]
    exact (p.out.class_iff (q.out.pull e)).mp
      ((p.out.class_eq (q.out.pull e)).mpr
        (h p.out q.out (Quotient.out_eq p) (Quotient.out_eq q)))
  · intro h P Q hP hQ
    apply (pull_intertwiner_iff e P Q).mpr
    rw [representative_character p P hP, representative_character q Q hQ]
    exact h

theorem classTransport_representatives (P : FiniteIrrep H) (Q : FiniteIrrep K)
    (hP : P.classOf = p) (hQ : Q.classOf = q) :
    classTransport e p q ↔ Nonempty (P.act.Equiv (Q.pull e).act) := by
  rw [classTransport_iff, pull_intertwiner_iff, representative_character p P hP,
    representative_character q Q hQ]

theorem classTransport_lines (χ : H →* ℂ) (ψ : K →* ℂ) :
    classTransport e (FiniteIrrep.line χ).classOf (FiniteIrrep.line ψ).classOf ↔
      χ = ψ.comp e.toMonoidHom := by
  rw [classTransport_representatives e _ _ (FiniteIrrep.line χ) (FiniteIrrep.line ψ) rfl rfl]
  exact ⟨fun h ↦ by
    have hh := (pull_intertwiner_iff e _ _).mp h
    rwa [FiniteIrrep.character_line, FiniteIrrep.character_line] at hh,
    pull_line_intertwiner e χ ψ⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
