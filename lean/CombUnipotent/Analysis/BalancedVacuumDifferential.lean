import CombUnipotent.Analysis.BalancedVacuumGeneration
import CombUnipotent.Analysis.BalancedVacuumPair

/-!
# The balanced quaternionic vacuum from the oscillator differential

The compact generation and polar decomposition inputs are both discharged.
The remaining infinitesimal input concerns every Schwartz pair at the identity.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Oscillator

variable {l : ℕ} {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {hd : C.IsHoweDual D}
  {R : C.MatrixModel G} {S : D.MatrixModel H} {A : Oscillator (G × H) l}

/-- Weyl infinitesimal action on the Schwartz model for all compact
one-parameter subgroups, in the frame of the annihilation polarization. -/
structure Differential (A : Oscillator (G × H) l) (R : C.MatrixModel G)
    (S : D.MatrixModel H) (hd : C.IsHoweDual D) where
  basis : Module.Basis (Fin l) ℂ (C.polarization D)
  derived : ∀ p q X Y, R.Curve p X → S.Curve q Y → ∀ u v : Model l,
    HasDerivAt (fun t ↦ pairing ((A.atPoint (p t,q t)).op u) v)
      (pairing (weyl (compactMatrix hd basis X Y) u) v) 0

namespace Differential
variable (T : A.Differential R S hd)

def of_strong (b : Module.Basis (Fin l) ℂ (C.polarization D))
    (h : ∀ p q X Y, R.Curve p X → S.Curve q Y → ∀ u : Model l,
      HasDerivAt (fun t ↦ wave ((A.atPoint (p t,q t)).op u))
        (wave (weyl (compactMatrix hd b X Y) u)) 0) :
    A.Differential R S hd where
  basis := b
  derived p q X Y hp hq :=
    (Generator.of_strong (A := A) (p := fun t ↦ (p t,q t))
      (M := compactMatrix hd b X Y) (Prod.ext hp.zero hq.zero)
      (fun s t ↦ Prod.ext (hp.add s t) (hq.add s t)) (h p q X Y hp hq)).derived

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

def generators (T : A.Differential R S hd) (hC : C.ε * C.d = -1) :
    A.CompactGenerators (R.compact.prod S.compact) hd where
  basis := T.basis
  generators := {g | ∃ p q X Y, R.Curve p X ∧ S.Curve q Y ∧ g = (p 1,q 1)}
  dense := by
    have hD : D.ε * D.d = -1 := by rw [hd.ε_eq,hd.d_eq,neg_mul_neg,hC]
    let s := {g | ∃ p q X Y, R.Curve p X ∧ S.Curve q Y ∧ g = (p 1,q 1)}
    exact fun _ hg ↦ subset_closure
      (R.curve_prod S hC hD (Subgroup.closure s)
        (fun p q X Y hp hq ↦ Subgroup.subset_closure ⟨p,q,X,Y,hp,hq,rfl⟩) hg)
  derivative := by
    rintro _ ⟨p,q,X,Y,hp,hq,rfl⟩
    exact ⟨fun t ↦ (p t,q t), X, Y,
      ⟨Prod.ext hp.zero hq.zero, fun s t ↦ Prod.ext (hp.add s t) (hq.add s t),
        T.derived p q X Y hp hq⟩,rfl⟩

def balanced (T : A.Differential R S hd) (hq : C.ε * C.d = -1)
    (hC : C.gradingSignature.1 = C.gradingSignature.2)
    (hD : D.gradingSignature.1 = D.gradingSignature.2) : A.Balanced :=
  (T.generators hq).balanced R S hC hD

open BMSZ.ClassicalSpace in
def balanced_CD {p n : ℕ} {R : (quaternionicSymplectic p p).MatrixModel G}
    {S : (quaternionicOrthogonal n).MatrixModel H}
    (T : A.Differential R S (quaternionic_dual p p n)) : A.Balanced :=
  quaternionic_CD R S (T.generators (show (-1:ℂ)*1 = -1 from mul_one _))

open BMSZ.ClassicalSpace in
def balanced_DC {p n : ℕ} {R : (quaternionicOrthogonal n).MatrixModel G}
    {S : (quaternionicSymplectic p p).MatrixModel H}
    (T : A.Differential R S (quaternionic_dual p p n).symm) : A.Balanced :=
  quaternionic_DC R S (T.generators (show (1:ℂ)*(-1) = -1 from one_mul _))

end Differential
end BMSZ.Analysis.Heisenberg.Oscillator
