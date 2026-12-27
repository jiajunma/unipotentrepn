import CombUnipotent.Analysis.ActualExtension

/-!
# The numerical content of Construction Lemma 7.1

The first embedded summand is the reversed signature. Both
orthogonal types are admitted on either side of the inclusion.
-/

noncomputable section
namespace BMSZ.Analysis.ActualExtension
open RootDensity

def orth (s : Signature) : Prop := s.kind = .B ∨ s.kind = .D

/-- The three signatures at the beginning of Construction §7. -/
structure Ambient (a b o : Signature) : Prop where
  left : o.p = a.q + b.p
  right : o.q = a.p + b.q
  kinds : (orth o ∧ orth a ∧ orth b) ∨ (o.kind = a.kind ∧ o.kind = b.kind)

variable {a b o : Signature} (h : Ambient a b o)
include h

theorem Ambient.dim : o.dim = a.dim + b.dim := by
  simp only [Signature.dim,h.left,h.right]
  omega

theorem Ambient.rank : a.rank ≤ o.rank := by
  have hv := a.valid
  rw [Signature.rank,Signature.rank,h.left,h.right]
  rcases h.kinds with ⟨ho,ha,_⟩|⟨he,_⟩
  · rcases ho with ho|ho <;> rcases ha with ha|ha <;> rw [ho,ha] <;> simp
  · rw [he]
    cases e : a.kind <;> rw [e] at hv <;> simp only [Valid] at hv ⊢ <;> omega

theorem Ambient.mult : o.kind.mult = a.kind.mult := by
  rcases h.kinds with ⟨ho,ha,_⟩|⟨he,_⟩
  · rcases ho with ho|ho <;> rcases ha with ha|ha <;> rw [ho,ha] <;> rfl
  · rw [he]

theorem Ambient.beta : o.kind.beta = a.kind.beta := by
  rw [Kind.beta,Kind.beta,h.mult]

theorem Ambient.nu : o.kind.nu o.dim = a.kind.nu a.dim + b.dim := by
  rw [h.dim,Nat.cast_add]
  rcases h.kinds with ⟨ho,ha,_⟩|⟨he,_⟩
  · rcases ho with ho|ho <;> rcases ha with ha|ha <;> rw [ho,ha] <;>
      simp only [Kind.nu] <;> ring
  · rw [he]
    cases a.kind <;> simp only [Kind.nu] <;> ring

theorem Ambient.chamber {t : Coord a.rank} (ht : t ∈ a.chamber) :
    embed h.rank t ∈ o.chamber := embed_chamber h.rank ht

theorem Ambient.psi (t : Coord a.rank) :
    BMSZ.Analysis.psi o.kind.mult (embed h.rank t) = BMSZ.Analysis.psi a.kind.mult t := by
  rw [h.mult,psi_embed]

variable {Ξ : Coord a.rank → ℝ} {Ξ' V : Coord o.rank → ℝ} {η : ℝ}

theorem Ambient.restrict
    (H : HC a.kind.alpha a.kind.beta (a.kind.nu a.dim) Ξ)
    (H' : HC o.kind.alpha o.kind.beta (o.kind.nu o.dim) Ξ')
    (hv : IsBounded o.kind.mult η Ξ' V) :
    IsBounded a.kind.mult (η + b.dim) Ξ (V ∘ embed h.rank) := by
  rw [Kind.alpha,h.mult,h.beta,h.nu] at H'
  rw [h.mult] at hv
  exact restrict_bound (by linarith [show 0 < a.kind.mult/2 from a.kind.alpha_pos])
    H H' hv (embed h.rank) (mass_embed _) (moment_embed _)

/-- The restriction of the ambient Ξ estimate. The geometric input is
the Cartan representative of the embedded group element. -/
theorem lemma_7_1
    (H : HC a.kind.alpha a.kind.beta (a.kind.nu a.dim) Ξ)
    (H' : HC o.kind.alpha o.kind.beta (o.kind.nu o.dim) Ξ') :
    IsBounded a.kind.mult b.dim Ξ (Ξ' ∘ embed h.rank) := by
  have hc : 0 ≤ o.kind.mult := by linarith [show 0 < o.kind.mult/2 from o.kind.alpha_pos]
  simpa only [zero_add] using h.restrict H H' (xi_bounded hc H')

end BMSZ.Analysis.ActualExtension
