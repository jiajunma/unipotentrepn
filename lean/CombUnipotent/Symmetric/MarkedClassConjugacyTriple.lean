import CombUnipotent.Symmetric.MarkedClassConjugacyPullback

/-! # Conjugation of all three entries with irreducible classes as coefficients -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module FiniteIrrep _root_.BMSZ.Counting.Symmetric.Marked.Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]

/-- The class family is unrestricted. The order and basis give the Cartan map. -/
structure ClassTriple (n : ℕ) (ρ : G →* W ≃ₗ[ℂ] W) where
  B : Basis (Fin n) ℂ W
  order : S n
  comm : IsMulCommutative (lineGroup B ρ)
  Γ : (Fin n → ℤ) → IrrepClasses (lineGroup B ρ)

variable {n : ℕ} {ρ : G →* W ≃ₗ[ℂ] W} (P Q : ClassTriple n ρ)

abbrev ClassTriple.H := lineGroup P.B ρ

def ClassTriple.scalar : Triple n ρ :=
  letI := P.comm
  ⟨P.B, P.order, fun ν ↦ FiniteIrrep.characterEquiv P.H (P.Γ ν)⟩

def ClassTriple.ofLine (T : Triple n ρ) (h : IsMulCommutative T.H) : ClassTriple n ρ :=
  ⟨T.B, T.order, h, fun ν ↦ (FiniteIrrep.line (T.χ ν)).classOf⟩

theorem ClassTriple.ofLine_scalar : ClassTriple.ofLine P.scalar P.comm = P := by
  letI := P.comm
  exact congrArg (fun Γ ↦ ClassTriple.mk P.B P.order P.comm Γ)
    (line_family_inverse P.Γ)

theorem ClassTriple.scalar_ofLine (T : Triple n ρ) (h : IsMulCommutative T.H) :
    (ClassTriple.ofLine T h).scalar = T :=
  congrArg (fun χ ↦ Triple.mk T.B T.order χ)
    (funext fun ν ↦ FiniteIrrep.character_line (T.χ ν))

def ClassTriple.Agrees (g : G) (hm : P.H.map (MulAut.conj g).toMonoidHom = Q.H) : Prop :=
  letI := Q.comm
  ∀ ν, classTransport (((MulAut.conj g).subgroupMap P.H).trans (MulEquiv.subgroupCongr hm))
    (P.Γ ν) (Q.Γ ν)

def ClassTriple.Conjugate : Prop :=
  ∃ (g : G) (hm : P.H.map (MulAut.conj g).toMonoidHom = Q.H),
    P.scalar.Along Q.scalar g ∧ P.Agrees Q g hm

theorem class_agrees_iff (g : G) (hm : P.H.map (MulAut.conj g).toMonoidHom = Q.H) :
    P.Agrees Q g hm ↔ P.scalar.Agrees Q.scalar g := by
  letI := P.comm
  letI := Q.comm
  exact forall_congr' fun ν ↦
    (classTransport_iff _ (P.Γ ν) (Q.Γ ν)).trans
      (conjugate_character_iff P.H Q.H g hm _ _)

theorem class_conjugate_iff :
    P.Conjugate Q ↔ P.scalar.Conjugate Q.scalar := by
  constructor
  · rintro ⟨g, hm, hd, hc⟩
    exact ⟨g, hm, hd, (class_agrees_iff P Q g hm).mp hc⟩
  · rintro ⟨g, hm, hd, hc⟩
    exact ⟨g, hm, hd, (class_agrees_iff P Q g hm).mpr hc⟩

theorem class_conjugate_permutation (hQ : Separates Q.B ρ) :
    P.Conjugate Q ↔ ∃ (σ : S n) (g : G), Carries P.B Q.B σ (ρ g) ∧
      Q.order * σ = P.order ∧ ∃ hm, P.Agrees Q g hm := by
  constructor
  · rintro ⟨g, hm, hd, hc⟩
    obtain ⟨σ, he⟩ := conjugate_subgroup_permutation P.B Q.B ρ hQ g hm
    exact ⟨σ, g, he, (P.scalar.along_iff Q.scalar he).mp hd, hm, hc⟩
  · rintro ⟨σ, g, he, ho, _, hc⟩
    exact ⟨g, subgroup_of_permutation P.B Q.B ρ g σ he,
      (P.scalar.along_iff Q.scalar he).mpr ho, hc⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
