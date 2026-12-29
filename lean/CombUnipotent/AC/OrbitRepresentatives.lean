import CombUnipotent.AC.OrbitSpanComposition

/-! # Representatives of isomorphism types along an open orbit
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop} {X Y Z : ModuleCat.{0} R} {d e : G}



/-- Objects in the ambient class admitting a common comparison with X. -/
def sources (D S : ModuleCat.{0} R → Prop) (v : ModuleCat.{0} R → G)
    (X : ModuleCat.{0} R) : Set (ModuleCat.{0} R) :=
  {U | D U ∧ ∃ d, compares D S v U X d}

/-- Fix a single representative by choosing from the set itself. The
fallback is used only outside the ambient class. -/
def representative (L : Set (ModuleCat.{0} R)) : ModuleCat.{0} R :=
  if h : L.Nonempty then h.choose else ModuleCat.of R R

theorem representative_mem (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → S U)
    (hx : D X) : representative (sources D S v X) ∈ sources D S v X := by
  have hi := away_iso hz (LinearEquiv.refl R X)
  have he : (sources D S v X).Nonempty :=
    ⟨X, hx, 0, X, hx, _, _, hi, hi, (sub_self _).symm⟩
  rw [representative, dif_pos he]
  exact he.choose_spec

variable (hd : subquotients D) (hs : subquotients S) (he : extensionsIn D S)
    (hp : ∀ U V : ModuleCat.{0} R, D U → D V → D (ModuleCat.of R (U × V)))
    (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → S U)
    (h : additive S v)


include hd hs he hp h in
theorem compares.sources_eq (hx : D X) (hy : D Y) (a : compares D S v X Y d) :
    sources D S v X = sources D S v Y := by
  ext U
  constructor
  · rintro ⟨hu,e,b⟩
    exact ⟨hu,e+d,compares.trans hd hs he hp h hu hx hy b a⟩
  · rintro ⟨hu,e,b⟩
    exact ⟨hu,e+ -d,compares.trans hd hs he hp h hu hy hx b a.symm⟩

end BMSZ.AC.Orbit
