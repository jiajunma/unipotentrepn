import CombUnipotent.Symmetric.MarkedModules

/-! # Systems of representatives for cross-action orbits -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open MulAction
open scoped Classical

variable {n : ℕ} {Z T : Type*} [MulAction (S n) Z] {U : Marked n → Prop}
  (e : Z ≃ Subtype U) (he : ∀ (g : S n) z, (e (g • z)).val = g • (e z).val)

include he in
theorem orbit_compare (z t : Z) :
    z ∈ orbit (S n) t ↔ (e z).val ∈ orbit (S n) (e t).val := by
  rw [mem_orbit_iff, mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, (he g t).symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, e.injective (Subtype.ext ((he g t).trans hg))⟩

def orbitEquiv : Quotient (orbitRel (S n) Z) ≃ Classes U :=
  Quotient.congr e (orbit_compare e he)

theorem orbitEquiv_mk (z : Z) :
    orbitEquiv e he (Quotient.mk _ z) = orbitClass U (e z) := rfl

/-- The index labels the orbit. The representative may be any point in it. -/
def Represents (U : Marked n → Prop) (a : Classes U → Marked n) : Prop :=
  ∀ c, (a c).profile = c.out.val.profile

theorem represents_iff (a : Classes U → Z) :
    Represents U (fun c ↦ (e (a c)).val) ↔
      ∀ c, orbitEquiv e he (Quotient.mk _ (a c)) = c := by
  apply forall_congr'
  intro c
  change (e (a c)).val.profile = c.out.val.profile ↔ _
  rw [← class_eq U (e (a c)) c.out, orbitEquiv_mk]
  exact (congrArg (orbitClass U (e (a c)) = ·) (Quotient.out_eq c)).to_iff

theorem representatives_exist (U : Marked n → Prop) (f : T → Marked n)
    (hf : ∀ x, U x → ∃ t, f t = x) :
    ∃ r : Classes U → T, Represents U (fun c ↦ f (r c)) := by
  choose r hr using fun c : Classes U ↦ hf c.out.val c.out.property
  exact ⟨r, fun c ↦ congrArg Marked.profile (hr c)⟩

theorem Represents.move {a : Classes U → Marked n} (h : Represents U a) (c : Classes U) :
    ∃ g : S n, g • a c = c.out.val :=
  mem_orbit_iff.mp (((a c).orbit_iff c.out.val).mpr (h c).symm)

end BMSZ.Counting.Symmetric.Marked
