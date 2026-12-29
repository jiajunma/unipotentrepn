import CombUnipotent.AC.OrbitSpan
import CombUnipotent.AC.OrbitAwayComposition
import CombUnipotent.AC.OrbitPullback

/-! # Composition of comparisons along an open orbit
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    {D S : ModuleCat.{0} R → Prop} {X Y Z : ModuleCat.{0} R} {d e : G}

/-- Form the fibre product over the middle module. Both projections are
open isomorphisms, so their index contributions cancel. -/
theorem compares.trans (hd : subquotients D) (hs : subquotients S) (he : extensionsIn D S)
    (hp : ∀ U V : ModuleCat.{0} R, D U → D V → D (ModuleCat.of R (U × V)))
    (h : additive S v) (hx : D X) (hy : D Y) (hz : D Z)
    (a : compares D S v X Y d) (b : compares D S v Y Z e) : compares D S v X Z (d+e) := by
  obtain ⟨U, hu, f, g, hf, hg, rfl⟩ := a
  obtain ⟨V, hv, j, k, hj, hk, rfl⟩ := b
  let W := (g.coprod (-j)).ker
  have hw := sub_member hd (hp U V hu hv) W
  let p := (LinearMap.fst R U V).domRestrict W
  let q := (LinearMap.snd R U V).domRestrict W
  have hp' : away S p := away_first g j hs hj
  have hq' : away S q := away_second g j hs hg
  have ac := away_comp p f hd hs he hw hx hp' hf
  have bc := away_comp q k hd hs he hw hz hq' hk
  refine ⟨ModuleCat.of R W, hw, f.comp p, k.comp q, ac, bc, ?_⟩
  have i := open_index p g h hp' hg (away_comp p g hd hs he hw hy hp' hg)
  have j' := open_index q j h hq' hj (away_comp q j hd hs he hw hy hq' hj)
  have eq : g.comp p = j.comp q := square g j
  rw [eq, j'] at i
  rw [open_index p f h hp' hf ac, open_index q k h hq' hk bc]
  have c : index v g - index v j = index v q - index v p := by
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm (index v q) (index v j)] using i.symm
  calc
    _ = (index v g - index v j) + (index v k - index v f) := by abel
    _ = _ := by rw [c]; abel

end BMSZ.AC.Orbit
