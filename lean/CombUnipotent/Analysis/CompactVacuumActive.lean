import CombUnipotent.Analysis.CompactVacuumCharacter

/-! # Determination of the unitary-side vacuum character -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {G H : Type*} [Group G] [Group H]
  {S T : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {A : Defining S t} {X : Defining T r}


/-- A standard defining group, allowing the compact pullback model in type M. -/
structure Standard (A : Defining S t) where
  matched : Polar.Lie.Matched A.space S
  onto : Function.Surjective A.data.rep
  faithful : S.kind ≠ .M → Function.Injective A.data.rep
  mp : S.kind = .M → CompactLine.Metaplectic A

def Standard.line (a : Standard A) : CompactLine A :=
  CompactLine.canonical a.matched a.mp

namespace Fock

def Power (k : Kind) (v e : ℤ) : Prop :=
  (k = .M → v = e) ∧ (k ≠ .M → v = 2*e)

/-- Ordinary Howe pairs and the even orthogonal ambient group paired
with a metaplectic factor in the sum of two odd orthogonal spaces. -/
def Matching (S T : Signature) : Prop :=
  T.kind = S.kind.dual ∨ (S.kind = .M ∧ T.kind = .D) ∨ (S.kind = .D ∧ T.kind = .M)

theorem Matching.symm (h : Matching S T) : Matching T S := by
  rcases h with h|h|h
  · exact Or.inl (by rw [h]; cases S.kind <;> rfl)
  · exact Or.inr (Or.inr h.symm)
  exact Or.inr (Or.inl h.symm)

theorem power_matching (ht : Matching S T) (hu : unitaryGrade S.kind) :
    Power S.kind (imbalance T) (exponent S.kind (imbalance T)) := by
  rcases ht with ht|h|h
  case inr.inl => simp [Power,h.1,exponent]
  case inr.inr => simp [h.1,unitaryGrade] at hu
  have h := T.valid
  rcases hu with hu|hu|hu <;>
    simp [Valid,ht,hu,Kind.dual,Power,exponent,imbalance] at h ⊢ <;> omega

theorem Power.neg {k : Kind} {v e : ℤ} (a : Power k v e) : Power k (-v) (-e) :=
  ⟨fun hk ↦ congrArg Neg.neg (a.1 hk),fun hk ↦ by have := a.2 hk; omega⟩

def Deck (A : Defining S t) (f : H → ℂ) (e : ℤ) :=
  S.kind = .M → ∀ z : H, A.data.rep z = 1 → z ≠ 1 → f z = (-1:ℂ)^e

def Mult (A : Defining S t) (f : H → ℂ) :=
  ∀ k ∈ Kernel.compact A.data.rep, ∀ l ∈ Kernel.compact A.data.rep, f (k*l) = f k * f l

theorem odd_minus_one (e : ℤ) (he : e % 2 = 1) : (-1:ℂ) ^ e = -1 := by
  rw [show e = 2 * (e / 2) + 1 by omega,zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),
    zpow_mul,show (-1:ℂ) ^ (2 : ℤ) = 1 by norm_num,one_zpow,zpow_one,one_mul]

theorem active (a : CompactLine A) (hs : Function.Surjective A.data.rep)
    (hi : S.kind ≠ .M → Function.Injective A.data.rep)
    (hu : unitaryGrade S.kind) (f : H → ℂ) (hf : f 1 = 1) (hm : Mult A f)
    {v e : ℤ} (hg : Deck A f e) (hp : Power S.kind v e)
    (hsq : ∀ k ∈ Kernel.compact A.data.rep, f k ^ 2 = gradeDet A k ^ v)
    {k} (hk : k ∈ Kernel.compact A.data.rep) :
    f k = a.value k ^ e := by
  obtain ⟨z,u,hz,hh,rfl⟩ := a.square_deck hu hs hk
  have hz' : f z = a.value z ^ e := by
    by_cases he : z = 1
    · rw [he,hf,a.one,one_zpow]
    have ht : S.kind = .M := by
      by_contra hn
      exact he (hi hn (hz.trans (map_one _).symm))
    rw [hg ht _ hz he,a.deck ht hz he]
  have hu' : gradeDet A u ^ v = (a.value u ^ 2) ^ e := by
    by_cases ht : S.kind = .M
    · rw [a.square ht _ hh,hp.1 ht]
    have he : S.kind = .C ∨ S.kind = .Dstar := hu.imp_right (fun h ↦ h.resolve_left ht)
    rw [a.det he _ hh,hp.2 ht,zpow_mul]
    norm_num
  have hh' := (Kernel.compact A.data.rep).mul_mem hh hh
  rw [hm _ (ker_compact hz) _ hh',hm _ hh _ hh,a.mul _ (ker_compact hz) _ hh',a.mul _ hh _ hh,
    hz',← sq,hsq _ hh,hu',← sq,mul_zpow]

end Fock
end BMSZ.Analysis.Symplectic.Two
