import UltimateL_WoodinGHMembershipTest

/-! From pointwise stability to arbitrary internal prefix bounds,
using internal induction with a definable predicate. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R C : M.Domain} (real : Baire_d J w R) {f g : M.Domain → M.Domain}

set_predicate GhMatch / ghMatch_m (n x y) in M :=
  ⟪∀ i ∈ n, ∀ v, rd_entry0_sat_l(i,v,x) ↔ rd_entry0_sat_l(i,v,y)⟫

set_predicate GhNeighborhood / ghNeighborhood_m (w R G x a n) in M :=
  ⟪∃ m ∈ w, ∀ y ∈ R, ∀ b, rd_entry0_sat_l(y,b,G) → GhMatch(m,x,y) → GhMatch(n,a,b)⟫

include real in
theorem gh_name_continuous (a : GhRealName (M := M) w f)
    {x : M.Domain} (xf : Fn0_d w w x) :
    ∀ n, M.mem n w → ∃ m, M.mem m w ∧ ∀ y, Fn0_d w w y → GhNear (M := M) m x y →
      GhNear (M := M) n (f x) (f y) := by
  obtain ⟨G,_,read⟩ := a.1
  have hw := real.1
  have af := a.2.2 x xf
  apply hw.induction (fun n => ∃ m, M.mem m w ∧ ∀ y, Fn0_d w w y → GhNear (M := M) m x y →
    GhNear (M := M) n (f x) (f y))
  · let u := f x
    obtainₛ B,b := ⟪n ∈ w | GhNeighborhood(w,R,G,x,u,n)⟫
    refine ⟨B,fun n => (b n).trans (and_congr_right fun _ => ?_)⟩
    constructor
    · rintro ⟨m,mw,h⟩
      exact ⟨m,mw,fun y yf => h y ((real.2 y).mpr (fn0_function_l K yf)) _ ((read y yf _).mpr rfl)⟩
    · rintro ⟨m,mw,h⟩
      refine ⟨m,mw,?_⟩
      intro y yr v yv
      have yf := fn0_of_function_l K ((real.2 y).mp yr)
      obtain rfl := (read y yf v).mp yv
      exact h y yf
  · intro n empty
    obtain ⟨o,_,ow⟩ := hw.1.1
    exact ⟨o,ow,fun _ _ _ i hi => (empty i hi).elim⟩
  · rintro n nw ⟨m,mw,old⟩ l suc
    obtain ⟨v,_,p,pair,px⟩ := af.2.1 n nw
    obtain ⟨j,jw,step⟩ := a.2.1 x xf p
    obtain ⟨k,kw,mk,jk⟩ := gh_max_nat Z (hw.isOrdinal K) mw jw
    refine ⟨k,kw,?_⟩
    intro y yf near i il t
    rcases (suc i).mp il with h|eq
    · exact old y yf (gh_near_down mk near) i h t
    obtain rfl := Z.1.eq_of_same_members _ _ eq
    have py := (step y yf (gh_near_down jk near)).mp px
    have one {z} (zf : Fn0_d w w z) (pz : M.mem p z) :
        Rd_entry_d i t z ↔ t = v :=
      ⟨fun e => (fn0_function_l K zf).1.2 _ _ _ e ⟨p,pair,pz⟩,
        fun e => e.symm ▸ (show Rd_entry_d i v z from ⟨p,pair,pz⟩)⟩
    exact (one af px).trans (one (a.2.2 y yf) py).symm

set_predicate GhReadingComp / ghReadingComp_m (G H x a) in M :=
  ⟪∃ y, rd_entry0_sat_l(x,y,H) ∧ rd_entry0_sat_l(y,a,G)⟫

include real in
theorem gh_reading_comp (a : GhReading (M := M) w f) (b : GhRealName (M := M) w g) :
    GhReading (M := M) w (f ∘ g) := by
  obtain ⟨G,og,u⟩ := a
  obtain ⟨H,oh,v⟩ := b.1
  let φ : BinarySchema 2 := ⟨closedₛ ghReadingComp_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [G,H].get i,fun _ => w⟩
  have law x (xf : Fn0_d w w x) d : GhReadingComp (M := M) G H x d ↔ d = f (g x) := by
    refine ⟨?_,fun e => ⟨g x,(v x xf _).mpr rfl,(u _ (b.2.2 x xf) d).mpr e⟩⟩
    rintro ⟨y,xy,yd⟩
    obtain rfl := (v x xf _).mp xy
    exact (u _ (b.2.2 x xf) d).mp yd
  obtain ⟨h,⟨D,od,r⟩,k⟩ := gh_reading_make Z real φ ρ
    (Fin.cases og (Fin.cases oh (fun i => i.elim0))) (S := GhReadingComp (M := M) G H) (by
      intro x d
      simp only [φ,schema_eval,ghReadingComp_sat_l Z.1]
      rfl) (fun x xf => ⟨_,(law x xf _).mpr rfl,fun d e => ((law x xf d).mp e).symm⟩)
  exact ⟨D,od,fun x xf d => (r x xf d).trans (by rw [(law x xf _).mp (k x xf)]; rfl)⟩

#print axioms gh_name_continuous
#print axioms gh_reading_comp
end UltimateL.Intro.RankMarker
