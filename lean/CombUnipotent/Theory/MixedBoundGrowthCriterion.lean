import CombUnipotent.Theory.MixedBoundGrowthExchange
import CombUnipotent.Theory.CentralInvariant

/-! # An upper growth bound at a fixed central character -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Module Submodule

variable {R : Type} [Ring R] [Algebra ℂ R] {I J : TwoSidedIdeal R}
  {V W : Submodule ℂ R} {n d : ℕ}


open TypeAPacket
variable {Z : Type} {F : Central.Extension R Z} {χ : Character R}

theorem companion (u : Duflo R) (F : Central.Extension R Z) (χ : Character R) :
    Growth (maximal u (F.other χ)) d → Growth (maximal u χ) d := by
  intro h
  exact h.transport F.swap (fun x hx ↦ (Central.maximal_pull u χ F.swap x).mpr hx)

theorem criterion [IsNoetherianRing R] (u : Duflo R) (h : F.Equations χ I)
    (hu : Growth I n) (hl : ∀ d < n, ¬ Growth (maximal u χ) d) :
    ∃ m, Power (F.core u χ) m I := by
  apply power_of_primes
  intro J hij hp
  obtain ⟨M,hjm,hm⟩ := Central.extend hp.1
  have hc := (F.all_maximal u χ M).mp ⟨hm,fun z ↦ hjm (hij (h z))⟩
  rcases hjm.eq_or_lt with he|ht
  · rw [he]
    rcases hc with rfl|rfl
    · exact inf_le_left
    exact inf_le_right
  obtain ⟨d,hd,hg⟩ := drop hp ht hm.1 (hu.quotient hij)
  apply (hl d hd ?_).elim
  rcases hc with rfl|rfl
  · exact hg
  exact companion u F χ hg

end BMSZ.Theory.MixedBound
