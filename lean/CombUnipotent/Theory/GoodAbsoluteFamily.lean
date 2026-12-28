import CombUnipotent.Theory.GoodAbsoluteStep
import CombUnipotent.Analysis.IntegralTenSelected

/-! # A common source bound for every term of (10.4) -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

/-- Existence on the actual completed spaces and control for any
realization which may occur in the doubled comparison. -/
def Controlled (S A : Stage) (x : ℕ) (e : ℝ) (X : Smooth A) (b : Witness X)
    {B : ClassicalGroup} {l : ℕ} (Ω : Oscillator (B.G × A.G) l)
    (χ : UnitaryCharacter A.G) : Prop :=
  (∃ p q c, 0 < c ∧ Nonempty (MatrixIntegral A.dg (coefficients (χ.twist X.π) b.pair)
    (fun g ↦ Ω.coeff (1,g)) p q c)) ∧
  ∀ p q c (M : MatrixIntegral A.dg (coefficients (χ.twist X.π) b.pair)
    (fun g ↦ Ω.coeff (1,g)) p q c), Moments S A x e M.integrand

open Analysis.SectionTen
variable {S A : Stage} {x : ℕ} {X : Smooth A} {U R : ClassicalGroup}
    (d : Successor S A x) (P : Program S A)
    (F : ClassicalGroup.Family A.toClassicalGroup U R S.sig.kind P.orbit A.signs)
    (b : Witness X)

include d in
theorem controlled {B : ClassicalGroup} {l : ℕ} (Ω : Oscillator (B.G × A.G) l)
    (χ : UnitaryCharacter A.G) {e : ℝ} (he : e = 0 ∨ S.sig.kind = .Cstar ∧ e = 2)
    (hn : (B.sig.dim : ℝ) + e = S.sig.dim)
    (D : DualPair B.native.defining A.native.defining Ω) (hd : A.sig.kind = B.sig.kind.dual) :
    Controlled S A x e X b Ω χ := by
  have ha := χ.strong X.π X.strong
  have hc := (χ.bounded X.π b.pair).mpr b.bound
  obtain ⟨p,q,c,I,hc',_⟩ := row d he hn D hd ha hc
  exact ⟨⟨p,q,c,hc',⟨I⟩⟩,fun _ _ _ M ↦ moments d he hn D hd ha hc M⟩

include d

theorem family (k : Cases S.sig.kind P.orbit) :
    Controlled S A x 0 X b (F.d k).first (F.γ k) := by
  have h := (test_data P.setup.part P.setup.star_even P.member k.property).1
  have hd : (F.S k).sig.dim = S.sig.dim :=
    ((congrArg (fun u : ℕ × ℕ ↦ u.1 + u.2) (F.signs k)).trans h).trans P.dim.symm
  exact controlled d b _ _ (.inl rfl) (by rw [hd,add_zero]) (F.d k).D (F.d k).src

theorem residual (hc : S.sig.kind = .Cstar) {ι : Type} (Z : F.Residue ι)
    (r : ι) (χ : UnitaryCharacter A.G) :
    Controlled S A x 2 X b (Z.d r).first χ := by
  have hd : (Z.H r).sig.dim + 2 = S.sig.dim := (Z.size r).trans P.dim.symm
  exact controlled d b _ _ (.inr ⟨hc,rfl⟩) (by exact_mod_cast hd) (Z.d r).D (Z.d r).src

end BMSZ.Theory.GoodAbsolute
