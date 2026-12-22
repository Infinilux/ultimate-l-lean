import UltimateL_WoodinLocalUBBuild

/-! Exact absoluteness for the rank-restricted topology test. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
local_alias "tr" => v_transitive_l I d.rank
variable (k : K.Models ZF)

include k in
theorem topology_low {X T : M.Domain} (hX : M.mem X d.X)
    (top : Topology (M := M) X T) : M.mem T d.X := by
  obtain ⟨P, hp⟩ := ZF.exists_powerSet k (⟨X, hX⟩ : K.Domain)
  apply v_subset_mem_l I d.rank P.property
  intro U hu
  have sub := top.1.2.1 U hu
  let u : K.Domain := ⟨U, v_subset_mem_l I d.rank hX sub⟩
  exact (hp u).mpr (fun a ha => sub a.val ha)

theorem topology_to_cut {X T : K.Domain}
    (top : Topology (M := M) X.val T.val) : Topology (M := K) X T := by
  have full := rank_inclusion tr d.ne
  refine ⟨⟨top.1.1, fun u hu x hx => top.1.2.1 u.val hu x.val hx, ?_⟩, ?_⟩
  · intro u hu v hv
    obtain ⟨W, hw, law⟩ := top.1.2.2 u.val hu v.val hv
    exact ⟨⟨W, tr _ T.property _ hw⟩, hw, fun a ha => law a.val ha⟩
  · intro s sub
    have sub' : M.MemberSubset s.val T.val := by
      intro U hu
      obtain ⟨u, h, rfl⟩ := (full s U).mp hu
      exact sub u h
    obtain ⟨W, hw, law⟩ := top.2 s.val sub'
    refine ⟨⟨W, tr _ T.property _ hw⟩, hw, fun x hx => (law x.val hx).trans ?_⟩
    constructor
    · rintro ⟨U, hu, a⟩
      exact ⟨⟨U, tr _ s.property _ hu⟩, hu, a⟩
    · rintro ⟨u, hu, a⟩
      exact ⟨u.val, hu, a⟩

theorem continuous_to_cut {w R X T f : K.Domain}
    (c : Continuous (M := M) w.val R.val X.val T.val f.val) :
    Continuous (M := K) w R X T f := by
  refine ⟨(rt_fn_l tr d.ne Z.1 X R f).mpr c.1, ?_⟩
  intro i hi j hj
  obtain ⟨U, hu, law⟩ := c.2 i.val hi j.val hj
  refine ⟨⟨U, tr _ T.property _ hu⟩, hu, fun x hx => (law x.val hx).trans ?_⟩
  constructor
  · rintro ⟨r, hr, e, m⟩
    let a : K.Domain := ⟨r, tr _ R.property _ hr⟩
    exact ⟨a, hr, (rt_entry_l tr d.ne Z.1 x a f).mpr e, (rt_entry_l tr d.ne Z.1 i j a).mpr m⟩
  · rintro ⟨r, hr, e, m⟩
    exact ⟨r.val, hr, (rt_entry_l tr d.ne Z.1 x r f).mp e, (rt_entry_l tr d.ne Z.1 i j r).mp m⟩

theorem certificate_from_cut {w R A X T f F : K.Domain}
    (cert : BaireCertificate (M := K) w R A X T f F) :
    BaireCertificate (M := M) w.val R.val A.val X.val T.val f.val F.val := by
  have full := rank_inclusion tr d.ne
  refine ⟨⟨(rt_fn_l tr d.ne Z.1 w T F).mp cert.1.1, ?_⟩, ?_⟩
  · intro i hi D hd e U hu x hx
    obtain ⟨a, ha, rfl⟩ := (full w i).mp hi
    obtain ⟨b, hb, rfl⟩ := (full T D).mp hd
    obtain ⟨u, hu', rfl⟩ := (full T U).mp hu
    obtain ⟨v, hv, rfl⟩ := (full u x).mp hx
    obtain ⟨y, hy, h⟩ := cert.1.2 a ha b hb ((rt_entry_l tr d.ne Z.1 a b F).mpr e)
      u hu' v hv
    exact ⟨y.val, hy, h⟩
  · obtain ⟨U, hu, law⟩ := cert.2
    refine ⟨U.val, hu, ?_⟩
    intro x hx on
    obtain ⟨a, ha, rfl⟩ := (full X x).mp hx
    have rp : ResidualPoint (M := K) w T F a :=
      fun i hi D hd e => on i.val hi D.val hd ((rt_entry_l tr d.ne Z.1 i D F).mp e)
    refine (law a ha rp).trans ?_
    constructor
    · rintro ⟨r, hr, e, m⟩
      exact ⟨r.val, hr, (rt_entry_l tr d.ne Z.1 a r f).mp e, m⟩
    · rintro ⟨r, hr, e, m⟩
      obtain ⟨q, hq, rfl⟩ := (full R r).mp hr
      exact ⟨q, hq, (rt_entry_l tr d.ne Z.1 a q f).mpr e, m⟩

include k in
theorem localUBAt_iff_cut_ub {w r a : K.Domain} :
    LocalUBAt Z d w.val r.val a.val ↔ UniversalBaire (M := K) w r a := by
  refine ⟨localUBAt_to_cut_ub Z d k, ?_⟩
  intro ub X T f hX top cont
  let x : K.Domain := ⟨X, hX⟩
  let t : K.Domain := ⟨T, topology_low Z d k hX top⟩
  let g : K.Domain := ⟨f, graph_low Z d k (r := x) (a := r)
    (fn0_function_l (ZF.modelsKP Z) cont.1)⟩
  obtain ⟨F, cert⟩ := ub x t g (topology_to_cut Z d top) (continuous_to_cut Z d cont)
  exact ⟨F.val, certificate_from_cut Z d cert⟩

#print axioms topology_to_cut
#print axioms continuous_to_cut
#print axioms certificate_from_cut
#print axioms localUBAt_iff_cut_ub
end UltimateL.Intro.RankMarker
