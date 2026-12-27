import CombUnipotent.Analysis.IntegralTenLine
import CombUnipotent.Analysis.IntegralTenSuccessive

/-! # Rank zero at the base and uniform bounds on the initial character -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial

variable {A : Stage} {X : Smooth A}

theorem small_rank {s : Signature} (h : s.dim ≤ 1) : s.rank = 0 := by
  have hv := s.valid
  unfold Signature.dim at h
  cases e : s.kind <;> rw [e] at hv <;> simp only [Signature.rank,e,Valid] at hv ⊢ <;> omega

theorem small_predecessor (h : A.sig.dim ≤ 1) : Predecessor A := by
  intro y ys hy
  have hp := A.positive y (by rw [hy]; exact List.mem_cons_self)
  have he := Neutral.size_of_shift A.dimension
  rw [hy,List.sum_cons] at he
  have hh : (A.sig.kind = .C ∨ A.sig.kind = .Cstar) ∧ ys.sum = 0 := by
    cases e : A.sig.kind <;> rw [e] at he <;> simp only [Neutral.size] at he <;> simp <;> omega
  rcases hh with ⟨e|e,hz⟩
  · exact ⟨⟨.D,0,0,rfl⟩,by rw [e]; rfl,by simp [Signature.dim,Kind.shift,hz]⟩
  · exact ⟨⟨.Dstar,0,0,rfl⟩,by rw [e]; rfl,by simp [Signature.dim,Kind.shift,hz]⟩

theorem bounded_zero_rank {n : ℕ} (hn : n = 0) (c η : ℝ) (Ξ : Coord n → ℝ)
    (hΞ : ∀ t, 0 < Ξ t) : IsBounded c η Ξ (fun _ ↦ 1) := by
  subst n
  refine ⟨(Ξ 0)⁻¹,0,inv_pos.mpr (hΞ _),fun t ↦ ?_⟩
  rw [Subsingleton.elim t 0,rank_zero_psi,invariantPoly,pow_zero,mul_one,mul_one,
    inv_mul_cancel₀ (hΞ _).ne']

namespace Line
variable (L : Line X)

theorem bound (h : A.sig.rank = 0) :
    Bounded A.native.geometry A.sig.kind.mult A.order A.native.profile X.π L.pair := by
  let p := normSeminorm ℂ ℂ
  have hp : Continuous p := continuous_norm
  refine ⟨fun _ ↦ 1,p.comp L.coord.toLinearEquiv.toLinearMap,p,fun _ ↦ one_pos,
    (definition_6_5 A.native.geometry (fun a ↦ (A.native.hc.pos a).le) _).mpr
      ⟨_,bounded_zero_rank h _ _ _ A.native.hc.pos,fun _ ↦ le_rfl⟩,
    hp.comp L.coord.continuous,hp,fun g x y ↦ ?_⟩
  change ‖L.coord (X.π g x) * y‖ ≤ ‖L.coord x‖ * ‖y‖ * 1
  rw [L.equivariant,norm_mul,norm_mul,L.character.unit,one_mul,mul_one]

def witness (h : A.sig.rank = 0) : Witness X where
  U := ℂ
  pair := L.pair
  dual := L.dual
  paired := L.paired
  conjugation := L.conjugation
  dense := L.dense
  form := L.positive
  bound := L.bound h

end Line

end InductionStep

end BMSZ.Analysis.SectionTen
