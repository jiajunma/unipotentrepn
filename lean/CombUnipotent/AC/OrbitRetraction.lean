import CombUnipotent.AC.OrbitOpenLength
import CombUnipotent.AC.OrbitRefinement

/-! # A retraction of additive readings to a closed complement
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop} {X Y Z : ModuleCat.{0} R} {d e : G}


variable (hd : subquotients D) (hs : subquotients S) (he : extensionsIn D S)
    (hp : ∀ U V : ModuleCat.{0} R, D U → D V → D (ModuleCat.of R (U × V)))
    (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → S U)
    (h : additive S v)

variable (hc : scalarComparison D S)
variable {l : ModuleCat.{0} R → ℕ} (hl : openLength D S l)

/-- Extend a reading by filtration totals, with zero outside the ambient class. -/
def extend (D S : ModuleCat.{0} R → Prop) (v : ModuleCat.{0} R → G)
    (X : ModuleCat.{0} R) : G :=
  if t : ∃ d, total D S v X d then t.choose else 0

include hd hl in
theorem extend_spec (hx : D X) : total D S v X (extend D S v X) := by
  have t := total_exists (v := v) hd hl hx
  rw [extend, dif_pos t]
  exact t.choose_spec

include hd hs he hp hz h hc hl in
theorem extend_reading : additive D (extend D S v) := by
  constructor
  · intro X Y e
    by_cases hx : D X
    · have a := total.iso hd hs he hp hz h hc (extend_spec (v := v) hd hl hx) e
      exact total.unique hd hs he hp hz h hc a (extend_spec hd hl (hd.1 e hx))
    have hy : ¬ D Y := fun a ↦ hx (hd.1 e.symm a)
    have out (Z : ModuleCat.{0} R) (hn : ¬ D Z) : extend D S v Z = 0 := by
      unfold extend
      apply dif_neg
      rintro ⟨_,t⟩
      cases t with
      | leaf hz => exact hn hz
      | join hz => exact hn hz
    rw [out X hx, out Y hy]
  · intro X hx U
    obtain ⟨a,b⟩ := hd.2 X hx U
    exact total.unique hd hs he hp hz h hc (extend_spec hd hl hx)
      (.join hx U (extend_spec hd hl a) (extend_spec hd hl b))

include hd hs he hp hz h hc hl in
theorem extend_small (hx : D X) (ha : S X) : extend D S v X = v X := by
  have ht : single S X := fun U ↦ Or.inl (hs.2 X ha U).1
  have a := total.of_single hd hs he hp hz h hc (extend_spec (v := v) hd hl hx) ht
  simpa only [factorValue, if_pos ha] using a

end BMSZ.AC.Orbit
