import CombUnipotent.Symmetric.MarkedCharts

/-! # The four restrictions of the type A orbit table in Section 7.1 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv OAI.Saxl
open scoped Classical

variable {n : ℕ} {x y : Marked n}

def unrestricted (_ : Marked n) := True

def atSignature (pq : Orbit.Signs) (x : Marked n) := x.profile.signature = pq

def perfect (x : Marked n) := ∀ i, x.partner i ≠ i

theorem perfect.no_solo (h : x.perfect) (b : Bool) : Fintype.card (x.Solo b) = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun i ↦ h i.val i.prop.1⟩

theorem perfect.rank (h : x.perfect) : n = 2 * x.profile.t := by
  simpa [h.no_solo, profile] using x.total.symm

theorem perfect.signature (h : x.perfect) : x.profile.signature = (n / 2, n / 2) := by
  have he : n / 2 = x.profile.t := by have := h.rank; omega
  have hc : x.profile.c = 0 := h.no_solo false
  simp only [Profile.signature, profile_d, h.no_solo, hc, he, add_zero]

theorem perfect.same (hx : x.perfect) (hy : y.perfect) : x.profile = y.profile :=
  x.profile_eq _ ((hx.no_solo false).trans (hy.no_solo false).symm)
    ((hx.no_solo true).trans (y.profile_d.trans (hy.no_solo true)).symm)

theorem perfect_paired (a : Matching.Pairing n) : (paired a).perfect := a.prop.2

theorem perfect_iff_even : Nonempty {x : Marked n // x.perfect} ↔ ∃ t, n = 2 * t := by
  constructor
  · rintro ⟨x, h⟩
    exact ⟨_, h.rank⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, perfect_paired (Matching.standard (Matching.letters t))⟩

theorem signature_iff (pq : Orbit.Signs) :
    Nonempty {x : Marked n // atSignature pq x} ↔ pq.1 + pq.2 = n := by
  constructor
  · rintro ⟨x, h⟩
    rw [← show x.profile.signature = pq from h, Profile.sig_total]
  · intro h
    let p : Profile n := ⟨0, pq.2, by omega⟩
    refine ⟨standard p, ?_⟩
    rw [atSignature, profile_standard]
    apply Prod.ext <;> simp [Profile.signature, Profile.d, Profile.mid, p]
    omega

def realCharts (n : ℕ) : Charts (table unrestricted false) (Cartans.real n) :=
  charts (T := Cartans.real n) (fun p ↦ ⟨standard p, trivial⟩)
    (by
      intro p q h
      exact (profile_standard p).symm.trans (h.trans (profile_standard q)))
    (fun x ↦ ⟨x.val.profile, profile_standard _⟩) (fun p ↦ realizes_standard p false)

def unitaryCharts (n : ℕ) (pq : Orbit.Signs) :
    Charts (table (atSignature pq) true) (Cartans.unitary n pq) :=
  charts (T := Cartans.unitary n pq) (U := atSignature pq)
    (fun p ↦ ⟨standard p.val, by rw [atSignature, profile_standard]; exact p.prop⟩)
    (by intro p q h; exact Subtype.ext (by simpa only [profile_standard] using h))
    (fun x ↦ ⟨⟨x.val.profile, x.prop⟩, profile_standard _⟩) (fun p ↦ realizes_standard p.val true)

def pairedCharts (t : ℕ) (u : Bool) :
    Charts (table perfect u) (Cartans.paired t (!u)) :=
  charts (T := Cartans.paired t (!u)) (U := perfect)
    (fun _ ↦ ⟨_, perfect_paired (Matching.standard (Matching.letters t))⟩)
    (fun i j _ ↦ Subsingleton.elim (α := Unit) i j)
    (fun x ↦ ⟨(), (perfect_paired _).same x.prop⟩) (fun _ ↦ paired_realizes u t)

/-- For a quaternionic or a bad unitary factor the fixed-point-free family is
empty in odd rank. At rank zero it consists of one orbit. -/
def evenCharts (n : ℕ) (u : Bool) : Charts (table perfect u) (Cartans.even n (!u)) := by
  by_cases h : ∃ t, n = 2 * t
  · rw [h.choose_spec, Cartans.even_paired]
    exact pairedCharts h.choose u
  · rw [Cartans.even, dite_eq_right h]
    exact charts (T := Cartans.none n) (U := perfect) (fun i ↦ Empty.elim i)
      (fun i ↦ Empty.elim i) (fun x ↦ (h (perfect_iff_even.mp ⟨x⟩)).elim) (fun i ↦ Empty.elim i)

end BMSZ.Counting.Symmetric.Marked
