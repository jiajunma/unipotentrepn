import CombUnipotent.Analysis.NativeAmbient
import CombUnipotent.Analysis.NativeStar
import CombUnipotent.Analysis.ConvergentDouble

/-!
# Both iterated integrals with a prescribed first oscillator

The same block maps and normalized oscillators work for every admissible input,
unitary character and choice of excess in the second convergence test.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory RootDensity Symplectic Heisenberg QuotientDual
open Symplectic.Two ActualMargins TensorIdentification Sharp
open BMSZ.Theory.GoodIntegral
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {l m n : ℕ}

/-- A single completion of the prescribed first pair inside the given block system. -/
structure Doubling (P : SchrödingerPair S A) (B : Block.System A U R) where
  m : ℕ
  n : ℕ
  d : Diagram S A U R P.dim m n
  first : d.first = P.ω
  source : d.j = B.j
  target : d.ι = B.ι
  space : d.space = B.space
  standard : Block.StandardDiagram d

def SchrödingerPair.doubling (P : SchrödingerPair S A) (B : Block.System A U R)
    (hu : U.sig.kind = S.sig.kind.dual) : Doubling P B := by
  let h := (B.prescribe P.target P.dual hu (P := P.ω)).mp ⟨⟨P.model⟩,P.normalized⟩
  exact Classical.choice (show Nonempty (Doubling P B) from by
    obtain ⟨m,n,d,he,hj,hi,hs,hp⟩ := h
    exact ⟨⟨m,n,d,he,hj,hi,hs,hp⟩⟩)

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [ContinuousSMul ℂ E] {μ ε : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Diagram
variable (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)

/-- The comparison of the reverse order in (7.7) with the scalar lift on [s]. -/
def Reverse {a b c} (I : d.ScalarIntegral p a b c) {γ : UnitaryCharacter A.G}
    (Z : d.Integrals γ π J μ) : Prop :=
  ∃ (X : Product l m ≃L[ℂ] Model n) (hX : Splits X d.ambient d.first d.second d.j d.ι)
    (D : Controlled (TensorIdentification.coeff X d.ambient)
      (ambientRate S.sig A.sig U.sig (R := R.sig) R.native.coord S.native.coord)),
    Conclusions X Z hX D S.native.geometry A.native.geometry R.native.geometry
      S.native.profile R.native.profile ∧
    let M := Z.I.ambient D hX.first (laws X d.ambient d.j)
    Nonempty (PairedEquiv M.left M.right (Pairing.reduce (Z.I.target.form 1))
      ((Symplectic.target (d.linearOscillator p)).onQuotient I)
      ((Symplectic.target (d.linearOscillator p)).onRight I) (Pairing.reduce I.form))

/-- A fixed integral of the scalar representation works for all twists.
The fourth convergence test is expressed on its actual quotient. -/
def BothOrders (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ ε : ℝ) : Prop :=
  d.AtLevel π J μ ε ∧
  Convergent S.linearPart.native.geometry S.linearPart.sig.kind.mult
    (S.linearPart.sig.kind.nu S.linearPart.sig.dim) R.sig.dim S.linearPart.native.profile
    (unitRep S.linearPart) (LinearMap.mul ℂ ℂ) ∧
  ∃ a b c, ∃ I : d.ScalarIntegral p a b c, 0 < c ∧
    Projects (d.linearOscillator p) I (unitRep S.linearPart) ∧
    ∀ γ : UnitaryCharacter A.G,
      ConvergentPair A.native.geometry R.native.geometry A.sig.kind.mult U.sig.dim
        A.native.profile R.native.profile (γ.twist π) J
        ((Symplectic.target (d.linearOscillator p)).onQuotient I) (Pairing.reduce I.form) ∧
      ∀ Z : d.Integrals γ π J μ, d.Reverse p I Z

omit [IsTopologicalAddGroup V] [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem both_orders (he : 0 < ActualMargins.second S.sig A.sig U.sig)
    (h : d.AtLevel π J μ ε) : d.BothOrders p π J μ ε := by
  obtain ⟨a,b,c,I,hc,hp,_⟩ := unit_integral (d.linear_model p) d.linear_dual (d.scalar_size he)
  refine ⟨h,d.scalar_convergence he,a,b,c,I,hc,hp,fun γ ↦ ?_⟩
  have hr (Z : d.Integrals γ π J μ) : d.Reverse p I Z := by
    obtain ⟨X,hX,D,H⟩ := ((h γ).2.2 Z).1.1
    let M := Z.I.ambient D hX.first (laws X d.ambient d.j)
    exact ⟨X,hX,D,H,⟨(d.scalar_equiv p X M I).choose⟩⟩
  refine ⟨?_,hr⟩
  obtain ⟨Z⟩ := (h γ).2.1
  obtain ⟨X,hX,D,H,⟨e⟩⟩ := hr Z
  obtain ⟨μ',η,hμ,ha,hb⟩ := H.tests.2.2.2
  rw [d.src, Kind.dual_mult]
  exact ⟨μ',η,hμ,ha,e.bounded.mp hb⟩

end Diagram

namespace Doubling
variable {P : SchrödingerPair S A} {B : Block.System A U R} (F : Doubling P B)
  (hπ : ∀ x, Continuous fun g ↦ π g x)

include hπ

/-- The three strict inequalities in A03, with no extra margin. -/
theorem proposition_7_4
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hd : 0 < ActualMargins.first S.sig A.sig μ)
    (he : 0 < ActualMargins.second S.sig A.sig U.sig)
    (hj : S.sig.kind.delta < ActualMargins.first S.sig A.sig μ +
      ActualMargins.second S.sig A.sig U.sig) :
    F.d.BothOrders F.standard π J μ 0 := by
  have hm : Margins S.sig A.sig U.sig μ := ⟨F.d.src,F.d.tgt,hd,he,hj⟩
  apply F.d.both_orders F.standard he
  apply F.d.estimates_at_level (OscillatorChoice.phases F.standard) hπ hb hm
  exact (Symplectic.second_iff S.sig A.sig U.sig μ 0).mpr (by simpa using And.intro he hj)

/-- A prescribed nonnegative excess for the second lift. The same source
exponent works in both integrals for all unitary twists. -/
theorem shifted (hε : 0 ≤ ε) (he : ε < ActualMargins.second S.sig A.sig U.sig)
    (h : Convergent A.native.geometry A.sig.kind.mult
      (A.sig.kind.nu A.sig.dim + loss S.sig.kind.delta (ActualMargins.second S.sig A.sig U.sig - ε))
      S.sig.dim A.native.profile π J) :
    ∃ μ, Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J ∧
      F.d.BothOrders F.standard π J μ ε := by
  obtain ⟨μ,hb,hl⟩ := F.d.estimates_of_convergent
    (OscillatorChoice.phases F.standard) hπ hε he h
  exact ⟨μ,hb,F.d.both_orders F.standard (hε.trans_lt he) hl⟩

end Doubling
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
