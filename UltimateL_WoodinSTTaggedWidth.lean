import UltimateL_WoodinSTWidthSupremum
import UltimateL_WoodinGHCountableTower

/-! The countable join must retain the sections, not project away
the tag. Each section is pulled back through an actual internal
prefix map. No uniform choice of an uncountable family is made. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ z i W F P : M.Domain}

include Z in
private theorem gh_st_cons_match {x y v u j : M.Domain}
    (real : Baire_d J w R) (zero : ∀ a, ¬ M.mem a z)
    (xr : M.mem x R) (yr : M.mem y R) (vr : M.mem v R)
    (xy : GhTailPair (M:=M) x y) (zy : Rd_entry_d z i y)
    (uv : GhTailPair (M:=M) u v) (zv : Rd_entry_d z i v)
    (jw : M.mem j w) (near : Initial (M:=M) j x u) : MatchAt (M:=M) j y v := by
  intro b jb
  rcases Internal.omega_cases_eq_l K real.1 zero jw with eq|⟨k,kw,kj⟩
  · subst j
    exact ((real.2 y).mp yr).1.2 z i b zy jb ▸ zv
  obtain ⟨a,_,ka⟩ := ((real.2 x).mp xr).2.2 k kw
  obtain ⟨c,_,jc⟩ := ((real.2 v).mp vr).2.2 j jw
  have eq := (xy k j a b kj ka jb).symm.trans (uv k j a c kj (near k kj.predecessor_mem a ka) jc)
  exact eq.symm ▸ jc

include Z in
theorem gh_st_cons_map (real : Baire_d J w R) (zero : ∀ a, ¬ M.mem a z)
    (zw : M.mem z w) (iw : M.mem i w) :
    ∃ h, Map (M:=M) w R h ∧ ∀ x y, Rd_entry_d x y h →
      GhTailPair (M:=M) x y ∧ Rd_entry_d z i y := by
  obtainₛ (point) h,fn,read :=
    ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhTailPair(x,y) ∧ rd_entry0_sat_l(z,i,y)⟫ using J
  case total =>
    intro x xr
    obtain ⟨y,yf,xy,zy⟩ := gh_cons Z real.1 (fn0_of_function_l K ((real.2 x).mp xr)) zero zw iw
    have yr := (real.2 y).mpr (fn0_function_l K yf)
    exact ⟨y,yr,xy,zy⟩
  case unique =>
    rintro x xr y v ⟨yr,xy,zy⟩ ⟨vr,xv,zv⟩
    have yf := fn0_of_function_l K ((real.2 y).mp yr)
    apply yf.ext_l Z.1 (fn0_of_function_l K ((real.2 v).mp vr))
    intro j jw
    obtain ⟨b,_,jb⟩ := yf.2.1 j jw
    exact ⟨b,jb,gh_st_cons_match Z real zero xr yr vr xy zy xv zv jw (fun _ _ _ => id) b jb⟩
  have tag x y (hxy : Rd_entry_d x y h) := ((read x y).mp hxy).2.2
  refine ⟨h,⟨fn0_of_function_l K fn,?_⟩,tag⟩
  intro x xr y yr hxy j jw
  refine ⟨j,jw,?_⟩
  intro u _ v vr huv
  exact gh_st_cons_match Z real zero xr yr vr (tag x y hxy).1 (tag x y hxy).2
    (tag u v huv).1 (tag u v huv).2 jw

/-- Reuse the presentation of the tagged table *before* deleting
its initial digit. Every chosen entry is a positive continuous
preimage of one and the same presented set. -/
theorem gh_st_tagged_width (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (fn : Fn0_d w P F)
    (each : ∀ n A, Rd_entry_d n A F → M.MemberSubset A R ∧ GhPresented Z w R θ A) :
    ∃ B, GhPresented Z w R θ B ∧
      ∀ n A, Rd_entry_d n A F → Reduces (M:=M) w R A B := by
  obtainₛ V,un := ⟪w ∪ R⟫
  obtainₛ W,_rel,read := ⟪n,x ∈ V | ∃ A, rd_entry0_sat_l(n,A,F) ∧ x ∈ A⟫ using J
  have law n A (na : Rd_entry_d n A F) x : Rd_entry_d n x W ↔ M.mem x A := by
    refine (read n x).trans ⟨?_,fun h => ⟨(un n).mpr (.inl (fn.bound_l na).1),
      (un x).mpr (.inr ((each n A na).1 x h)),A,na,h⟩⟩
    rintro ⟨_,_,Y,ny,xy⟩
    exact (fn0_function_l K fn).1.2 n Y A ny na ▸ xy
  have parts n (nw : M.mem n w) E (cell : GhIndexCell (M:=M) R W n E) :
      GhPresented Z w R θ E := by
    obtain ⟨A,_,na⟩ := fn.2.1 n nw
    obtain rfl : E=A := Z.1.eq_of_same_members E A fun x => (cell x).trans
      ⟨fun h => (law n A na x).mp h.2,fun h => ⟨(each n A na).1 x h,(law n A na x).mpr h⟩⟩
    exact (each n E na).2
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtain ⟨p,_,L,pt,lf,cert⟩ := gh_countable_components Z real ad dc th idx parts
  obtain ⟨G,tag⟩ := gh_tagged_table Z idx zero zw real.1 lf cert
  have pres := gh_tagged_tower Z idx zero zw real.1 lf cert tag
  obtain ⟨E,test⟩ := gh_accepted_sets Z w R p
  refine ⟨E G,⟨p,pt,I,G,idx,pres,test G⟩,?_⟩
  intro n A na
  obtain ⟨h,map,cons⟩ := gh_st_cons_map Z real zero zw (fn.bound_l na).1
  refine ⟨h,map,?_⟩
  intro x xr y yr xy
  have tagged := gh_tagged_read Z idx zero zw real.1 lf cert tag
    (fn0_of_function_l K ((real.2 x).mp xr)) (fn0_of_function_l K ((real.2 y).mp yr))
    (cons _ _ xy).1 (cons _ _ xy).2
  exact ((test G y).trans ((and_iff_right yr).trans (tagged.trans (law n A na x)))).symm

#print axioms gh_st_cons_map
#print axioms gh_st_tagged_width
end UltimateL.Intro.RankMarker
