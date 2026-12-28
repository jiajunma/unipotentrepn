import CombUnipotent.Theory.SiegelFrobeniusChart

/-! # The normalized series action and descent to the actual full lift -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {χ : UnitaryCharacter R.G} {P : Subgroup R.G} {α : P →* ℂ}

variable {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ψ : u.frame.native.large →* ℂ} {L : Sections R} (B : ScalarSection u ψ L)
  (T : Distribution d χ (u.frame.native.char ψ))

variable (f : Model n →L[ℂ] L.X) (hf : ∀ v, B.compact (f v) = T.values v)
include T hf

theorem intertwines (g : R.G) (v : Model n) : f (twisted d χ g v) = L.τ g (f v) := by
  apply B.inj
  apply ContinuousMap.ext
  intro a
  obtain ⟨t,b,ht⟩ := u.frame.native.decompose (R.native.K.subtype a * g)
  rw [SiegelCharacter.compact_translate B ht,hf,hf,T.value,T.value]
  change T.eval ((twisted d χ (R.native.K.subtype a) * twisted d χ g) v) = _
  rw [← map_mul,ht,map_mul]
  exact T.stabilizer t _

theorem invariant (h : S.G) (v : Model n) : f (Symplectic.source d.ambient h v) = f v := by
  apply B.inj
  apply ContinuousMap.ext
  intro a
  rw [hf,hf,T.value,T.value]
  let w := (Symplectic.target d.ambient).act a.val v
  change T.eval (χ.val a.val • (Symplectic.target d.ambient).act a.val
    (Symplectic.source d.ambient h v)) = T.eval (χ.val a.val • w)
  rw [commutes d.ambient,map_smul,map_smul,T.invariant]

theorem kills : relations (Symplectic.source d.ambient) ≤ f.ker := by
  refine Submodule.topologicalClosure_minimal _ ?_ f.isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨h,v,rfl⟩
  apply LinearMap.mem_ker.mpr
  change f (_-_) = 0
  rw [map_sub,invariant B T f hf,sub_self]


omit hf in
theorem descent :
    ∃ e : StarExact.Full (Symplectic.source d.ambient) →L[ℂ] L.X,
      (∀ v, B.compact (e (proj (Symplectic.source d.ambient) v)) = T.values v) ∧
      ∀ g x, e (χ.val g • trivialAction d.ambient g x) = L.τ g (e x) := by
  obtain ⟨a,ha⟩ := extends_to_sections B T
  let e := (relations (Symplectic.source d.ambient)).liftQL a (kills B T a ha)
  refine ⟨e,ha,fun g x ↦ ?_⟩
  obtain ⟨v,rfl⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective x
  change e (χ.val g • trivialFull d.ambient g _) = _
  rw [trivialFull,residual_mk,← map_smul]
  exact intertwines B T a ha g v

end BMSZ.Theory.SiegelFrobenius
