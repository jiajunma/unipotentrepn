import CombUnipotent.Analysis.BalancedVacuumWeylOrder

/-!
# Applying the real-frame Weyl normalization to an actual dual pair

Only the derived action in the real Heisenberg frame is an external
normalization. The infinitesimal Hom calculation, the polarization in the
complex frame, and its trace are all derived.
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Heisenberg ClassicalSpace

variable {l : ℕ} {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

def readPoint (y : Point l) (i : Fin l × Bool) : ℂ :=
  if i.2 then y.q i.1 else y.p i.1

theorem read_point (x : Phase l) (z : ℝ) (i : Fin l × Bool) :
    readPoint (point x z) i = (x i : ℂ) := by
  rcases i with ⟨i,_|_⟩ <;> rfl

/-- The real symmetrized Weyl differential with central character exp(i z).
This condition uses only the supplied operator and its covariance action
on the real Heisenberg axes. -/
def WeylNormalization (A : Oscillator G l) : Prop :=
  ∀ (p : ℝ → G), p 0 = 1 → (∀ s t, p (s+t) = p s * p t) → Continuous p →
    ∀ T : PhaseMatrix l,
    (∀ i j, HasDerivAt (fun t ↦ readPoint ((A.atPoint (p t)).sym (point (unitAxis j) 0)) i)
      (T i j) 0) →
    ∀ u v : Model l, HasDerivAt (fun t ↦ pairing ((A.atPoint (p t)).op u) v)
      (pairing (realWeyl T u) v) 0

theorem WeylNormalization.of_strong {A : Oscillator G l}
    (h : ∀ (p : ℝ → G), p 0 = 1 → (∀ s t, p (s+t) = p s * p t) → Continuous p →
      ∀ T : PhaseMatrix l,
      (∀ i j, HasDerivAt (fun t ↦ readPoint ((A.atPoint (p t)).sym (point (unitAxis j) 0)) i)
        (T i j) 0) →
      ∀ u : Model l, HasDerivAt (fun t ↦ wave ((A.atPoint (p t)).op u))
        (wave (realWeyl T u)) 0) : WeylNormalization A := by
  intro p h₀ hadd hc T ht u v
  simp_rw [pairing_wave]
  exact ((innerSL ℂ (wave v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _
    (h p h₀ hadd hc T ht u)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {hd : C.IsHoweDual D}
  [FiniteDimensional ℂ V]
  {R : C.MatrixModel G} {S : D.MatrixModel H} {A : Oscillator (G × H) l}
  {F : Adapted (C.howeSpace D hd) l}

/-- In particular the matrix in the derived action is determined by the
real action on Hom, with no extra matrix matching assumption. -/
def Implements.differential (e : Implements F R.rep S.rep A) (h : WeylNormalization A) :
    A.Differential R S hd where
  basis := F.annihilationBasis
  derived p q X Y hp hq u v := by
    have ht (i j) : HasDerivAt
        (fun t ↦ readPoint ((A.atPoint (p t,q t)).sym (point (unitAxis j) 0)) i)
        (F.phaseMatrix X Y i j) 0 := by
      simp_rw [e (p _,q _), read_point]
      exact F.tangent hp hq _ _
    have hh := h (fun t ↦ (p t,q t)) (Prod.ext hp.zero hq.zero)
      (fun s t ↦ Prod.ext (hp.add s t) (hq.add s t)) (hp.cont.prodMk hq.cont) _ ht u v
    rw [(F.phase_blocks hp hq).realWeyl_eq,← F.compact_phase] at hh
    exact hh

variable [FiniteDimensional ℂ W]

def Implements.balanced (e : Implements F R.rep S.rep A) (h : WeylNormalization A)
    (hq : C.ε * C.d = -1)
    (hC : C.gradingSignature.1 = C.gradingSignature.2)
    (hD : D.gradingSignature.1 = D.gradingSignature.2) : A.Balanced :=
  (e.differential h).balanced hq hC hD

def Implements.balanced_CD {p n : ℕ}
    {R : (quaternionicSymplectic p p).MatrixModel G}
    {S : (quaternionicOrthogonal n).MatrixModel H}
    {F : Adapted ((quaternionicSymplectic p p).howeSpace (quaternionicOrthogonal n)
      (Oscillator.quaternionic_dual p p n)) l}
    (e : Implements F R.rep S.rep A) (h : WeylNormalization A) : A.Balanced :=
  (e.differential h).balanced_CD

def Implements.balanced_DC {p n : ℕ}
    {R : (quaternionicOrthogonal n).MatrixModel G}
    {S : (quaternionicSymplectic p p).MatrixModel H}
    {F : Adapted ((quaternionicOrthogonal n).howeSpace (quaternionicSymplectic p p)
      (Oscillator.quaternionic_dual p p n).symm) l}
    (e : Implements F R.rep S.rep A) (h : WeylNormalization A) : A.Balanced :=
  (e.differential h).balanced_DC

end BMSZ.Analysis.Symplectic
