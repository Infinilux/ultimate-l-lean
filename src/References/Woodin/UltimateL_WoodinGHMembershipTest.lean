import UltimateL_WoodinGHSubsetTest

/-! Membership via a discrete name for the proposed member. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable (ox : Od_d X) (cover : GhPoolCover Z R X)
    {q H U L J₀ : M.Domain} {test : M.Domain → M.Domain → Prop}

variable {C : M.Domain} {f g t : M.Domain → M.Domain}
    (bot : GhComputes Z w θ I X (fun _ _ => False))

set_predicate GhNameMember / ghNameMember_m (G H T x y) in M :=
  ⟪∃ a b, rd_entry0_sat_l(x,a,G) ∧ rd_entry0_sat_l(x,b,H) ∧ rd_entry0_sat_l(y,a,T) ∧ a ∈ b⟫

include Z in
theorem gh_member_closed (hw : M.IsOmega w) (a : GhStable (M := M) w f)
    (b : GhStable (M := M) w g) (disc : GhDiscrete (M := M) w t) :
    GhPairClosed (M := M) w (fun x y => f x = t y ∧ M.mem (t y) (g x)) := by
  intro x y xf yf h
  obtain ⟨n,nw,fix⟩ := disc y yf
  have step d {u : M.Domain → M.Domain} (st : GhStable (M := M) w u) :
      ∃ z, f z = t y ∧ M.mem (t y) (g z) ∧ (M.mem d (u x) ↔ M.mem d (u z)) := by
    obtain ⟨m,mw,left⟩ := st x xf d
    obtain ⟨k,kw,mk,nk⟩ := gh_max_nat Z (hw.isOrdinal K) mw nw
    obtain ⟨z,r,zf,rf,p,q,eq,mem⟩ := h k kw
    rw [← fix r rf (gh_near_down nk q)] at eq mem
    exact ⟨z,eq,mem,left z zf (gh_near_down mk p)⟩
  constructor
  · apply Z.1.eq_of_same_members
    intro d
    obtain ⟨z,eq,_,same⟩ := step d a
    rw [eq] at same
    exact same
  · obtain ⟨_,_,mem,same⟩ := step (t y) b
    exact same.mpr mem

include real ad dc th index ox cover bot in
theorem gh_compute_member (labels : GhLabels (M := M) w C t)
    (a : GhName (M := M) w C f) (b : GhName (M := M) w C g) :
    GhComputes Z w θ I X (fun _ x => M.mem (f x) (g x)) := by
  obtain ⟨G,og,u⟩ := a.1
  obtain ⟨B,ob,v⟩ := b.1
  obtain ⟨T,ot,r⟩ := labels.1.1
  let φ : BinarySchema 3 := ⟨closedₛ ghNameMember_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [G,B,T].get i,fun _ => w⟩
  obtain ⟨H,oh,rd⟩ := gh_od_relation Z φ real.1 ρ (GhNameMember (M := M) G B T) (by
    intro x y
    simp only [φ,schema_eval,ghNameMember_sat_l Z.1]
    rfl) (gh_baire_od Z real) (Fin.cases og (Fin.cases ob (Fin.cases ot (fun i => i.elim0))))
  have law x y (xf : Fn0_d w w x) (yf : Fn0_d w w y) :
      Rd_entry_d x y H ↔ f x = t y ∧ M.mem (t y) (g x) := by
    refine (rd x y).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),
      (real.2 y).mpr (fn0_function_l K yf),t y,g x,(u x xf _).mpr h.1.symm,
      (v x xf _).mpr rfl,(r y yf _).mpr rfl,h.2⟩⟩
    rintro ⟨_,_,i,j,xi,xj,yi,h⟩
    obtain rfl := (u x xf i).mp xi
    obtain rfl := (v x xf j).mp xj
    have eq := (r y yf _).mp yi
    exact ⟨eq,eq ▸ h⟩
  have op := gh_closed_ex Z real ad dc th index ox cover oh law
    (gh_member_closed Z real.1 a.2.1 b.2.1 labels.2.1)
    (gh_negate Z real ad dc th index ox cover bot)
  apply gh_compute_congr Z op
  intro _ _ x xf
  constructor
  · rintro ⟨_,_,⟨eq,mem⟩,_⟩
    exact eq.symm ▸ mem
  · intro h
    obtain ⟨y,yf,eq⟩ := labels.2.2 _ (b.2.2 x xf _ h)
    exact ⟨y,yf,⟨eq.symm,eq.symm ▸ h⟩,id⟩

#print axioms gh_member_closed
#print axioms gh_compute_member
end UltimateL.Intro.RankMarker
