import CombUnipotent.Analysis.NativeRallisDenseGraph
import CombUnipotent.Analysis.NativeRallisProbeMatch

/-! # Recovering a closed invariant graph from the compressed isomorphism -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}

namespace Hecke


variable {J : Type} [Finite J] {φ : J → tests R} {a : Admitted R A} {b : Admitted R B}
    (u : image a φ ≃ₗ[ℂ] image b φ)

/-- Equate all observed translates in the two finite images. -/
def probeGraph : Submodule ℂ (A.V × B.V) where
  carrier := {z | ∀ j g, u (probe a φ j (A.act g z.1)) = probe b φ j (B.act g z.2)}
  add_mem' := by
    intro x y hx hy j g
    simp only [Prod.fst_add,Prod.snd_add,map_add,hx j g,hy j g]
  zero_mem' := by
    intro j g
    simp only [Prod.fst_zero,Prod.snd_zero,map_zero]
  smul_mem' := by
    intro c x hx j g
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,hx j g]

theorem probeGraph_closed : IsClosed (probeGraph u : Set (A.V × B.V)) := by
  let T := u.toContinuousLinearEquiv
  have e : (probeGraph u : Set (A.V × B.V)) =
      ⋂ j, ⋂ g, {z | T (probe a φ j (A.act g z.1)) = probe b φ j (B.act g z.2)} := by
    ext z
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    rfl
  rw [e]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun g ↦
    isClosed_eq (T.continuous.comp ((probe a φ j).continuous.comp ((A.cont g).comp continuous_fst)))
      ((probe b φ j).continuous.comp ((B.cont g).comp continuous_snd))

omit [Finite J] in
theorem probeGraph_stable :
    Relation.Stable (operators A) (operators B) (probeGraph u) := by
  intro g x y h j k
  have e := h j (k*g)
  rw [map_mul,map_mul] at e
  exact e

omit [Finite J] in
theorem has_probe {C : Theory.Action R.G} (c : Admitted R C) (ψ : J → tests R)
    (s : C.Simple) [Nontrivial (image c ψ)] (x : C.V)
    (h : ∀ j g, probe c ψ j (C.act g x) = 0) : x = 0 := by
  let M := ⨅ j, ⨅ g, ((probe c ψ j).comp (operators C g)).ker
  have e (y : C.V) : y ∈ M ↔ ∀ j g, probe c ψ j (C.act g y) = 0 := by
    simp only [M,Submodule.mem_iInf]
    rfl
  have hc : IsClosed (M : Set C.V) := by
    simp only [M,Submodule.coe_iInf]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun g ↦
      ((probe c ψ j).comp (operators C g)).isClosed_ker
  have ht : Stable C M := by
    intro g y hy
    apply (e _).mpr
    intro j k
    have hp := (e _).mp hy j (k*g)
    rw [map_mul] at hp
    exact hp
  rcases s.2 M hc ht with hb|hb
  · exact (Submodule.mem_bot ℂ).mp (hb ▸ (e x).mpr h)
  have hi : image c ψ ≤ ⊥ := by
    refine iSup_le fun j y hy ↦ ?_
    obtain ⟨z,rfl⟩ := hy
    have hz := (e z).mp (hb.symm ▸ Submodule.mem_top) j 1
    rw [map_one] at hz
    exact congrArg Subtype.val hz
  obtain ⟨z,hz⟩ := exists_ne (0 : image c ψ)
  exact (hz (Subtype.ext (hi z.prop))).elim

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
