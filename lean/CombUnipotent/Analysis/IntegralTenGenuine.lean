import CombUnipotent.Analysis.IntegralTenStep
import CombUnipotent.Analysis.CompactVacuum

/-! # Genuineness of the full lift for the metaplectic target -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open Symplectic Heisenberg Heisenberg.TensorIdentification CompletedTensor
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {l : ℕ} {Ω : Oscillator (G × H) l} {π : H →* (E →L[ℂ] E)}
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
open RootDensity Symplectic.Two
variable {s a : Signature} {t : G → Coord s.rank} {r : H → Coord a.rank}
  {X : Defining s t} {Y : Defining a r}
  {L : CompactLine X} {N : CompactLine Y}

/-- Action at the nonidentity element over the identity. -/
theorem deck_oscillator (T : DualPair X Y Ω) (h : Normalized Ω L N)
    (hs : s.kind = .M) (ha : a.kind = .B)
    (g : G) (he : X.data.rep g = 1) (hn : g ≠ 1) (v : Model l) :
    (Symplectic.target Ω).act g v = -v := by
  have hh : ∀ x, (Ω.atPoint (g,1)).sym x = (Ω.atPoint 1).sym x := by
    rintro ⟨u,p,c⟩
    rw [← point_join,T.implements,T.implements]
    simp only [Prod.fst_one,Prod.snd_one,he,map_one]
  obtain ⟨ζ,_,hz⟩ := (Ω.atPoint (g,1)).projective (Ω.atPoint 1) hh
  have hv := (Ω.atPoint (g,1)).value_smul _ hz
  have hv' : (Ω.atPoint 1).value = 1 := by rw [Implementer.value,Ω.one,Heisenberg.unit]
  rw [hv',mul_one] at hv
  have hvac := h.value (ker_compact he) (ker_compact (map_one Y.data.rep))
  rw [zeta,N.one,one_zpow,mul_one,(Fock.metaplectic_sign hs (Or.inl ha) L he hn).2,
    ite_eq_left ha,Oscillator.vacuum_eq] at hvac
  have hζ : ζ = -1 := hv.symm.trans hvac
  change (Ω.atPoint (g,1)).op v = _
  rw [hz,hζ,Ω.one,neg_one_smul]

def Genuine (X : Defining s t) {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (ρ : G →* (V →L[ℂ] V)) :=
  s.kind = .M → ∀ g : G, X.data.rep g = 1 → g ≠ 1 → ∀ x, ρ g x = -x

theorem genuine_full (T : DualPair X Y Ω) (h : Normalized Ω L N)
    (ha : a.kind = s.kind.dual) (π : H →* (E →L[ℂ] E))
    (γ : UnitaryCharacter G) (hγ : s.kind = .M → γ.val = 1) :
    Genuine X (lift Ω π γ) := by
  intro hs g he hn x
  have ht : a.kind = .B := by rw [ha,hs]; rfl
  have hT : (Symplectic.target Ω).onTensor E g = -(ContinuousLinearMap.id ℂ _) := by
    apply CompletedTensor.ext
    intro u v
    rw [Target.onTensor_pure,deck_oscillator T h hs ht _ he hn]
    exact map_neg (CompletedTensor.pure u) v
  obtain ⟨z,rfl⟩ := (differences Ω π).mkQ_surjective x
  change γ.val g • (differences Ω π).mkQ ((Symplectic.target Ω).onTensor E g z) = _
  rw [hγ hs,MonoidHom.one_apply,one_smul,hT]
  exact map_neg _ _

end InductionStep

end BMSZ.Analysis.SectionTen
