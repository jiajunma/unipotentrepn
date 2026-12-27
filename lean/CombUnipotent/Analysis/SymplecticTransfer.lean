import CombUnipotent.Analysis.SymplecticSummand
import CombUnipotent.Analysis.StarCompactPresent

/-! # The actual star integral of an ambient full lift -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {K K' K₀ : Type*} [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace K₀]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
open Real (exp)
open QuotientDual ActualMargins

variable [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Two

attribute [local instance] model_poly CompletedTensor.polynormable

open Heisenberg.TensorIdentification

variable [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
  (X : Product l m ≃L[ℂ] Model n)
  {j : G →* L} {ι : Y →* L} (hsplit : Splits X O B C j ι)

variable {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
  (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)


variable {F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀}
  (N : Normalization F j ι)
  (Z : Averages dh dg π J B C S T U t r μ Ξ')
  (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t))

open StarExact StarExact.IntegralTests

theorem Averages.reverse_coefficient (g : G) (x : Z.I.target.Left 1) (v : Z.I.target.Right 1) :
    Z.I.target.reduced (swapMove B) (Move.const (fun h ↦ C.coeff (1,h)) 1) g x v =
      Pairing.reduce (Z.I.target.form 1)
        ((Z.I.ambient D hsplit.first (laws X O j)).left (j g) x) v := by
  obtain ⟨x,rfl⟩ := (Z.I.target.form 1).ker.mkQ_surjective x
  obtain ⟨v,rfl⟩ := (Z.I.target.form 1).flip.ker.mkQ_surjective v
  exact (Z.I.direct_sum_pair D hsplit.first g x v).trans
    ((Z.I.ambient D hsplit.first (laws X O j)).coefficient (j g) x v).symm

variable [IsTopologicalAddGroup V]

theorem Averages.reverse_integral (h : Z.Matching X hsplit D) :
    let m := (Z.I.ambient D hsplit.first (laws X O j)).left
    Presents dg (coefficients π J) (Pairing.reduce (Z.I.target.form 1))
      (fun g ↦ m (j g)) (fun y ↦ m (ι y)) ((target C).onQuotient Z.I.left) := by
  obtain ⟨_,_,φ,_,_,hφ⟩ := h
  let I := IntegralTests.matrix Z.I.right (Z.reverse_coefficient X hsplit D)
  refine ⟨_,⟨I.transport φ.symm⟩,fun k x ↦ ?_⟩
  apply φ.injective
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact (hφ k x).symm

def trivialAction (O : Oscillator (L × H) n) :=
  induced (source O) (target O).act (commutes O)

/-- Here the input is the full trivial lift in Lemma 7.9. On the right the
output action is the iterated integral lift in (7.12). -/
theorem Averages.full_integral (h : Z.Matching X hsplit D) (e : Identified X Z hsplit D d Ξ) :
    ∃ P : Pairing (Full (Symplectic.source O)) (Z.I.target.Right 1),
      QuotientDual.Paired (trivialAction O)
        (Z.I.ambient D hsplit.first (laws X O j)).right P ∧
      Presents dg (coefficients π J) P
        (fun g ↦ trivialAction O (j g)) (fun y ↦ trivialAction O (ι y))
        ((target C).onQuotient Z.I.left) := by
  obtain ⟨u,_,hu⟩ := e.iso
  let T := Z.I.ambient D hsplit.first (laws X O j)
  refine ⟨(Pairing.reduce (Z.I.target.form 1)).comp u.toLinearEquiv.toLinearMap,?_,
    (Z.reverse_integral X hsplit D h).change u (fun g ↦ hu (j g)) (fun y ↦ hu (ι y))⟩
  have hp := T.paired
  constructor
  · exact hp.continuous.comp (u.continuous.prodMap continuous_id)
  · intro x hx
    exact u.injective ((hp.left _ hx).trans (map_zero u).symm)
  · intro v hv
    apply hp.right
    intro z
    obtain ⟨x,rfl⟩ := u.surjective z
    exact hv x
  · intro g x v
    exact (hp.adjoint g (u x) v).trans
      (congrArg (fun z ↦ Pairing.reduce (Z.I.target.form 1) z v) (hu g⁻¹ x).symm)


end Two
end BMSZ.Analysis.Symplectic
