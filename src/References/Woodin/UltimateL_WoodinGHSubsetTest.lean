import UltimateL_WoodinGHDigitNames

/-! Subset and equality of names. The modulus may depend on the
member under consideration. -/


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

set_predicate GhNameSubset / ghNameSubset_m (G H x) in M :=
  ⟪∃ a b, rd_entry0_sat_l(x,a,G) ∧ rd_entry0_sat_l(x,b,H) ∧ a ⊆ b⟫

include real ad dc th index ox cover bot in
theorem gh_compute_subset (a : GhName (M := M) w C f) (b : GhName (M := M) w C g) :
    GhComputes Z w θ I X (fun _ x => M.MemberSubset (f x) (g x)) := by
  obtain ⟨G,og,u⟩ := a.1
  obtain ⟨B,ob,v⟩ := b.1
  let φ : BinarySchema 2 := ⟨closedₛ ghNameSubset_m (.bound 2) (.bound 3) (.bound 1)⟩
  let ρ : Env M 2 := ⟨fun i => [G,B].get i,fun _ => w⟩
  obtain ⟨H,oh,rd⟩ := gh_od_relation Z φ real.1 ρ (fun x _ => GhNameSubset (M := M) G B x) (by
    intro x y
    simp only [φ,schema_eval,ghNameSubset_sat_l Z.1]
    rfl) (gh_baire_od Z real) (Fin.cases og (Fin.cases ob (fun i => i.elim0)))
  have law x y (xf : Fn0_d w w x) (yf : Fn0_d w w y) :
      Rd_entry_d x y H ↔ M.MemberSubset (f x) (g x) := by
    refine (rd x y).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),
      (real.2 y).mpr (fn0_function_l K yf),f x,g x,(u x xf _).mpr rfl,(v x xf _).mpr rfl,h⟩⟩
    rintro ⟨_,_,i,j,xi,xj,h⟩
    obtain rfl := (u x xf i).mp xi
    obtain rfl := (v x xf j).mp xj
    exact h
  have cl : GhPairClosed (M := M) w (fun x _ => M.MemberSubset (f x) (g x)) := by
    intro x y xf _ h d df
    obtain ⟨m,mw,left⟩ := a.2.1 x xf d
    obtain ⟨n,nw,right⟩ := b.2.1 x xf d
    obtain ⟨k,kw,mk,nk⟩ := gh_max_nat Z (real.1.isOrdinal K) mw nw
    obtain ⟨z,_,zf,_,near,_,sub⟩ := h k kw
    exact (right z zf (gh_near_down nk near)).mpr (sub d ((left z zf (gh_near_down mk near)).mp df))
  have op := gh_closed_ex Z real ad dc th index ox cover oh law cl
    (gh_negate Z real ad dc th index ox cover bot)
  exact gh_compute_congr Z op fun _ _ x xf =>
    ⟨fun ⟨_,_,h,_⟩ => h,fun h => ⟨x,xf,h,id⟩⟩

include real ad dc th index ox cover bot in
theorem gh_compute_equal (a : GhName (M := M) w C f) (b : GhName (M := M) w C g) :
    GhComputes Z w θ I X (fun _ x => f x = g x) := by
  apply gh_compute_congr Z (gh_compute_and Z real ad dc th index ox cover
    (gh_compute_subset Z real ad dc th index ox cover bot a b)
    (gh_compute_subset Z real ad dc th index ox cover bot b a))
  intro _ _ x _
  exact ⟨fun h => Z.1.eq_of_same_members _ _ fun d => ⟨h.1 d,h.2 d⟩,
    fun e => by rw [e]; exact ⟨fun _ h => h,fun _ h => h⟩⟩

#print axioms gh_compute_subset
#print axioms gh_compute_equal
end UltimateL.Intro.RankMarker
