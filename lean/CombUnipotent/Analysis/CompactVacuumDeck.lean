import CombUnipotent.Analysis.CompactVacuumInvolution

/-! # The deck action is forced in every positive metaplectic rank -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}


namespace Fock

/-- The deck convention in rank zero. No higher rank is prescribed. -/
def AtZero (A : Defining S t) (f : H → ℂ) (e : ℤ) :=
  S.p = 0 → Deck A f e

theorem force_deck (a : CompactLine A) (h : Polar.Lie.Matched A.space S)
    (hs : Function.Surjective A.data.rep)
    (f : H → ℂ) (hm : Mult A f) {v e : ℤ} (hz : AtZero A f e)
    (hp : Power S.kind v e)
    (hsq : ∀ k ∈ Kernel.compact A.data.rep, f k ^ 2 = gradeDet A k ^ v) :
    Deck A f e := by
  intro he z h₀ h₁
  by_cases hzero : S.p = 0
  · exact hz hzero he z h₀ h₁
  have hn : 0 < A.space.gradingSignature.1 := by rw [h.signature]; exact Nat.pos_of_ne_zero hzero
  have hu : unitaryGrade S.kind := Or.inr (Or.inl he)
  obtain ⟨k,hk,hk',hd⟩ := deck_involution A.space (a.phase hu) hn
  obtain ⟨u,rfl⟩ := hs k
  change gradeDet A u = -1 at hd
  have h₂ : z = u * u := by
    apply a.deck_eq he h₀ (by rw [map_mul,hk'])
    rw [a.deck he h₀ h₁,a.mul u hk u hk,← sq,a.square he u hk,hd]
  rw [h₂,hm _ hk _ hk,← sq,hsq u hk,hd,hp.1 he]

theorem active_standard (a : CompactLine A) (h : Standard A) (hu : unitaryGrade S.kind)
    (f : H → ℂ) (hf : f 1 = 1) (hm : Mult A f) {v e : ℤ} (hz : AtZero A f e)
    (hp : Power S.kind v e)
    (hsq : ∀ k ∈ Kernel.compact A.data.rep, f k ^ 2 = gradeDet A k ^ v)
    {k} (hk : k ∈ Kernel.compact A.data.rep) : f k = a.value k ^ e :=
  active a h.onto h.faithful hu f hf hm
    (force_deck a h.matched h.onto f hm hz hp hsq) hp hsq hk

end Fock
end BMSZ.Analysis.Symplectic.Two
