import UltimateL_WoodinThetaCut
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF) (d : RankCut Z)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => d.model Z
variable (k : K.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP k)
local_alias "tr" => v_transitive_l I d.rank

/-! Downward transfer for the topology definition of UB. No
well-foundedness or choice is needed. Only spaces in the rank are tested. -/

theorem cut_topology {X T : K.Domain} (h : Topology (M := K) X T) :
    Topology (M := M) X.val T.val := by
  have full := rank_inclusion tr d.ne
  refine ⟨⟨h.1.1,?_,?_⟩,?_⟩
  · intro U hu x hx
    obtain ⟨u,hu',rfl⟩ := (full T U).mp hu
    obtain ⟨a,ha,rfl⟩ := (full u x).mp hx
    exact h.1.2.1 u hu' a ha
  · intro U hu V hv
    obtain ⟨u,hu',rfl⟩ := (full T U).mp hu
    obtain ⟨v,hv',rfl⟩ := (full T V).mp hv
    obtain ⟨w,hw,law⟩ := h.1.2.2 u hu' v hv'
    refine ⟨w.val,hw,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (full X x).mp hx
    exact law a ha
  · intro S sub
    let s : K.Domain := ⟨S,v_subset_mem_l I d.rank T.property sub⟩
    obtain ⟨w,hw,law⟩ := h.2 s (fun a ha => sub a.val ha)
    refine ⟨w.val,hw,?_⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (full X x).mp hx
    refine (law a ha).trans ⟨?_,?_⟩
    · rintro ⟨u,hu,b⟩
      exact ⟨u.val,hu,b⟩
    · rintro ⟨U,hu,b⟩
      obtain ⟨u,hu',rfl⟩ := (full s U).mp hu
      exact ⟨u,hu',b⟩

theorem cut_continuous {w R X T f : K.Domain} (h : Continuous (M := K) w R X T f) :
    Continuous (M := M) w.val R.val X.val T.val f.val := by
  have full := rank_inclusion tr d.ne
  refine ⟨(rt_fn_l tr d.ne Z.1 X R f).mp h.1,?_⟩
  intro i hi j hj
  obtain ⟨a,ha,rfl⟩ := (full w i).mp hi
  obtain ⟨b,hb,rfl⟩ := (full w j).mp hj
  obtain ⟨u,hu,law⟩ := h.2 a ha b hb
  refine ⟨u.val,hu,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := (full X x).mp hx
  refine (law z hz).trans ⟨?_,?_⟩
  · rintro ⟨r,hr,l,m⟩
    exact ⟨r.val,hr,(rt_entry_l tr d.ne Z.1 z r f).mp l,(rt_entry_l tr d.ne Z.1 a b r).mp m⟩
  · rintro ⟨r,hr,l,m⟩
    obtain ⟨q,hq,rfl⟩ := (full R r).mp hr
    exact ⟨q,hq,(rt_entry_l tr d.ne Z.1 z q f).mpr l,(rt_entry_l tr d.ne Z.1 a b q).mpr m⟩

include k in
theorem cut_certificate {w R A X T f : K.Domain} {F : M.Domain}
    (h : BaireCertificate (M := M) w.val R.val A.val X.val T.val f.val F) :
    ∃ G, BaireCertificate (M := K) w R A X T f G := by
  have full := rank_inclusion tr d.ne
  let G : K.Domain := ⟨F,graph_low Z d k (fn0_function_l (ZF.modelsKP Z) h.1.1)⟩
  refine ⟨G,⟨(rt_fn_l tr d.ne Z.1 w T G).mpr h.1.1,?_⟩,?_⟩
  · intro i hi D hd entry U hu x hx
    obtain ⟨y,hy,b⟩ := h.1.2 i.val hi D.val hd ((rt_entry_l tr d.ne Z.1 i D G).mp entry)
      U.val hu x.val hx
    exact ⟨⟨y,tr _ U.property _ hy⟩,hy,b⟩
  · obtain ⟨U,hu,law⟩ := h.2
    refine ⟨⟨U,tr _ T.property _ hu⟩,hu,?_⟩
    intro x hx on
    have rp : ResidualPoint (M := M) w.val T.val F x.val := by
      intro i hi D hd entry
      obtain ⟨a,ha,rfl⟩ := (full w i).mp hi
      obtain ⟨b,hb,rfl⟩ := (full T D).mp hd
      exact on a ha b hb ((rt_entry_l tr d.ne Z.1 a b G).mpr entry)
    refine (law x.val hx rp).trans ⟨?_,?_⟩
    · rintro ⟨r,hr,l,m⟩
      obtain ⟨q,hq,rfl⟩ := (full R r).mp hr
      exact ⟨q,hq,(rt_entry_l tr d.ne Z.1 x q f).mpr l,m⟩
    · rintro ⟨r,hr,l,m⟩
      exact ⟨r.val,hr,(rt_entry_l tr d.ne Z.1 x r f).mp l,m⟩

include k in
theorem cut_ub_local {w R A : K.Domain}
    (ub : ∀ X T f, M.mem X d.X → Topology (M := M) X T →
      Continuous (M := M) w.val R.val X T f →
      ∃ F, BaireCertificate (M := M) w.val R.val A.val X T f F) :
    UniversalBaire (M := K) w R A := by
  intro X T f h c
  obtain ⟨F,b⟩ := ub _ _ _ X.property (cut_topology Z d h) (cut_continuous Z d c)
  exact cut_certificate Z d k b

include k in
theorem cut_ub {w R A : K.Domain}
    (ub : UniversalBaire (M := M) w.val R.val A.val) :
    UniversalBaire (M := K) w R A :=
  cut_ub_local Z d k (fun X T f _ => ub X T f)

#print axioms cut_ub_local
end UltimateL.Intro.RankMarker
