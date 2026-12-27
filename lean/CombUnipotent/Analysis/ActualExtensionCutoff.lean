import CombUnipotent.Analysis.ActualExtensionHaar
import CombUnipotent.Analysis.ActualMarginsResidual
import CombUnipotent.Analysis.CutoffGrowth

/-!
# Sign-safe restriction in the compact model for Theorem 7.5

Only the extension of the auxiliary estimates changes. We do not
assume a sign symmetry of the original group coefficient.
-/

noncomputable section
namespace BMSZ.Analysis.ActualExtension
open RootDensity MeasureTheory Cutoff

variable {a b o : Signature} {κ : ℕ}

theorem ambient_split (hb : b.kind = a.kind) (hl : b.p = a.p + κ) (hr : b.q = a.q + κ)
    (ho : o.kind = ActualMargins.ambientKind a) (hp : o.p = a.dim + κ) (hq : o.q = o.p) :
    Ambient a b o := by
  refine ⟨by rw [hp,Signature.dim,hl]; omega,by rw [hq,hp,Signature.dim,hr]; omega,?_⟩
  by_cases h : a.kind = .B
  · left
    simp [orth,ho,hb,ActualMargins.ambientKind,h]
  · right
    simp [ho,hb,ActualMargins.ambientKind,h]

variable {n m : ℕ} {G K : Type*} [MeasurableSpace G] [MeasurableSpace K]
  {dg : Measure G} {dk : Measure K} {s : Kind} {N M χ μ : ℝ}
  {U : G → ℝ} {ρ : G → K → ℂ}

/-- The scalar section supplied by the geometric model is only evaluated at
the correct unsigned coordinates. Extend both it and Ξ by precomposing
with absolute value to use the zero-padding interface of Cutoff.Radial. -/
theorem radial_of_embedding {J Ξ W : Coord n → ℝ} {Ξ' : Coord m → ℝ}
    (hn : n ≤ m) (T : Cartan dg J)
    (D : Density s.alpha s.beta (s.nu N) J)
    (H : HC s.alpha s.beta (s.nu N) Ξ) (H' : HC s.alpha s.beta (s.nu (2*N+M)) Ξ')
    (hw : IsBounded s.mult μ Ξ W) (hu : ∀ g, U g ≤ W (T.coord g))
    (σ : Coord m → K → ℂ)
    (he : ∀ g, spherical dk (ρ g) = spherical dk (σ (embed hn (T.coord g))))
    (wal : ExpBound (growth s.alpha s.beta (s.nu (2*N+M)) (exponent s (2*N+M) χ))
      (fun t ↦ spherical dk (σ t))) :
    ∃ l, Nonempty (Radial dg dk s N M χ μ n l U ρ) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨l,⟨⟨J,Ξ,Ξ' ∘ unsigned,T,D,H,hc_unsigned H',W,hw,hu,σ ∘ unsigned,?_,?_⟩⟩⟩
  · intro g
    rw [he,embed_unsigned,extend_pad]
    rfl
  · obtain ⟨C,k,hC,hbound⟩ := wal
    exact ⟨C,k,hC,fun t ↦ by simpa [growth,rho,poly] using hbound (unsigned t)⟩

/-- The actual dimension and rank data for the compact estimate, including
the possibility of a split D source with signed last coordinate. -/
theorem radial_of_ambient (h : Ambient a b o) {J Ξ W : Coord a.rank → ℝ}
    {Ξ' : Coord o.rank → ℝ} (hdim : b.dim = a.dim + 2*κ)
    (T : Cartan dg J) (D : Density a.kind.alpha a.kind.beta (a.kind.nu a.dim) J)
    (H : HC a.kind.alpha a.kind.beta (a.kind.nu a.dim) Ξ)
    (H' : HC o.kind.alpha o.kind.beta (o.kind.nu o.dim) Ξ')
    (hw : IsBounded a.kind.mult μ Ξ W) (hu : ∀ g, U g ≤ W (T.coord g))
    (σ : Coord o.rank → K → ℂ)
    (he : ∀ g, spherical dk (ρ g) = spherical dk (σ (embed h.rank (T.coord g))))
    (wal : ExpBound (growth o.kind.alpha o.kind.beta (o.kind.nu o.dim)
      (exponent o.kind o.dim χ)) (fun t ↦ spherical dk (σ t))) :
    ∃ l, Nonempty (Radial dg dk a.kind a.dim (2*κ) χ μ a.rank l U ρ) := by
  have hu' : (o.dim : ℝ) = 2*a.dim + 2*κ := by
    rw [h.dim,hdim]
    push_cast
    ring
  have hn : o.kind.nu o.dim = a.kind.nu (2*a.dim + 2*κ) := by
    rw [h.nu,ambient_nu,hdim]
    push_cast
    rfl
  have he' : exponent o.kind o.dim χ = exponent a.kind (2*a.dim + 2*κ) χ := by
    rw [exponent,exponent,h.mult,hu']
  rw [he',hn,Kind.alpha,h.mult,h.beta] at wal
  rw [hn,Kind.alpha,h.mult,h.beta] at H'
  exact radial_of_embedding h.rank T D H H' hw hu σ he wal

end BMSZ.Analysis.ActualExtension
