import UltimateL_WoodinSTBlendClosure

/-! Simultaneous closure under a fixed strategy and one strategy from
each encountered row, without a choice function on all the rows. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w D H X σ R : M.Domain}

theorem gh_st_restrict_count (hw : M.IsOmega w) (sub : M.MemberSubset X D)
    (small : M.CardinalLessOrEqual J D w) : M.CardinalLessOrEqual J X w := by
  obtain ⟨f,ff,inj⟩ := small
  exact gh_hull_number Z hw (F:=f) (fun x xx => ff.2.2 x (sub x xx)) inj

private theorem gh_st_strategy_not_ordinal (hw : M.IsOmega w)
    (hist : Fseq_space_d J w D H) (sf : M.IsSetFunctionFromTo J σ H D) :
    ¬ M.IsOrdinal σ := by
  obtain ⟨z,empty,zw⟩ := hw.1.1
  have emp : Fn0_d z D z :=
    ⟨fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim⟩
  obtain ⟨p,_,b,⟨s,t,one,pair,code⟩,bs⟩ := sf.2.2 z ((hist z).mpr ⟨z,zw,fn0_function_l K emp⟩)
  intro ord
  have eb := (ord.mem bs).empty_mem_of_nonempty K ⟨s,(code s).mpr (.inl rfl)⟩ empty
  rcases (code z).mp eb with e|e
  · exact empty z (e.symm ▸ (one z).mpr rfl)
  · exact empty z (e.symm ▸ (pair z).mpr (.inl rfl))

def GhSTStrategyClosed (w X σ : M.Domain) : Prop :=
  ∀ n, M.mem n w → ∀ h, Fn0_d n X h → ∀ p, Rd_entry_d h p σ → M.mem p X

set_option maxHeartbeats 1700000 in
theorem gh_st_blend_strategies (hw : M.IsOmega w) (dc : Dc_d J w)
    (od : M.IsOrdinal D) (hist : Fseq_space_d J w D H)
    (sf : Fn0_d H D σ) (R : M.Domain) :
    ∃ X, M.MemberSubset X D ∧ M.CardinalLessOrEqual J X w ∧ (∃ x, M.mem x X) ∧
      GhSTStrategyClosed (M:=M) w X σ ∧
      ∀ d, M.mem d X → (∃ t, Fn0_d H D t ∧ Rd_entry_d d t R) →
        ∃ t, Fn0_d H D t ∧ Rd_entry_d d t R ∧ GhSTStrategyClosed (M:=M) w X t := by
  obtain ⟨W,ws⟩ := ZF.exists_functionSpace Z J H D
  obtainₛ U,un := ⟪D ∪ W⟫
  obtainₛ Q,prod := ⟪U × H⟫ using J
  obtainₛ T,ur := ⟪Q ∪ U⟫
  obtainₛ F,_rel,read := ⟪p,x ∈ T | ∃ a ∈ U, ∃ h ∈ H, kpair0_sat_l(p,a,h) ∧
    ((a ∈ W ∧ rd_entry0_sat_l(h,x,a)) ∨ (a ∈ D ∧ x ∈ W ∧ rd_entry0_sat_l(a,x,R)))⟫ using J
  have rule a (au : M.mem a U) h (hh : M.mem h H) p (tag : KPair_d M p a h) x (xu : M.mem x U) :
      Rd_entry_d p x F ↔ ((M.mem a W ∧ Rd_entry_d h x a) ∨
        (M.mem a D ∧ M.mem x W ∧ Rd_entry_d a x R)) := by
    refine ⟨?_,fun r => (read p x).mpr
      ⟨(ur p).mpr (.inl ((prod p).mpr ⟨a,au,h,hh,tag⟩)),(ur x).mpr (.inr xu),a,au,h,hh,tag,r⟩⟩
    intro px
    obtain ⟨_,_,a',_,h',_,tag',r⟩ := (read p x).mp px
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact r
  have disj a (ad : M.mem a D) (aw : M.mem a W) : False :=
    gh_st_strategy_not_ordinal Z hw hist ((ws a).mp aw) (od.mem ad)
  have su := (un σ).mpr (.inr ((ws σ).mpr (fn0_function_l K sf)))
  obtain ⟨N,sn,nu,small,_,cl⟩ := gh_st_blend_closure Z hw dc su F
  obtainₛ X,cut := ⟪d ∈ D | d ∈ N⟫
  have xd : M.MemberSubset X D := fun x xx => ((cut x).mp xx).1
  have xn : M.MemberSubset X N := fun x xx => ((cut x).mp xx).2
  have closed a (an : M.mem a N) (aw : M.mem a W) : GhSTStrategyClosed (M:=M) w X a := by
    intro n nw h hf x hx
    have weaken Y (sub : M.MemberSubset X Y) : M.IsSetFunctionFromTo J h n Y := by
      have f := fn0_function_l K hf
      refine ⟨f.1,f.2.1,?_⟩
      intro i hi
      obtain ⟨p,px,ip⟩ := f.2.2 i hi
      exact ⟨p,sub p px,ip⟩
    have hh := (hist h).mpr ⟨n,nw,weaken D xd⟩
    have af := (ws a).mp aw
    have xu := (un x).mpr (.inl (af.output_mem_of_pairMember hx))
    obtain ⟨p,tag⟩ := J.total a h
    have eq := rule a (nu a an) h hh p tag
    obtain ⟨y,yn,py⟩ := cl a an n nw h p (fn0_of_function_l K (weaken N xn)) tag
      ⟨x,xu,(eq x xu).mpr (.inl ⟨aw,hx⟩)⟩
    have hy := ((eq y (nu y yn)).mp py).resolve_right (fun bad => disj a bad.1 aw)
    exact (cut x).mpr ⟨af.output_mem_of_pairMember hx,af.1.2 h y x hy.2 hx ▸ yn⟩
  have sc := closed σ sn ((ws σ).mpr (fn0_function_l K sf))
  obtain ⟨z,empty,zw⟩ := hw.1.1
  have emp (Y : M.Domain) : Fn0_d z Y z :=
    ⟨fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim,fun i hi => (empty i hi).elim⟩
  have zh := (hist z).mpr ⟨z,zw,fn0_function_l K (emp D)⟩
  obtain ⟨x,_,zx⟩ := (fn0_function_l K sf).2.2 z zh
  refine ⟨X,xd,gh_st_restrict_count Z hw xn small,⟨x,sc z zw z (emp X) x zx⟩,sc,?_⟩
  rintro d dx ⟨t,tf,dt⟩
  obtain ⟨p,tag⟩ := J.total d z
  have eq := rule d (nu d (xn d dx)) z zh p tag
  have tw := (ws t).mpr (fn0_function_l K tf)
  have tu := (un t).mpr (.inr tw)
  obtain ⟨a,an,pa⟩ := cl d (xn d dx) z zw z p (emp N) tag
    ⟨t,tu,(eq t tu).mpr (.inr ⟨xd d dx,tw,dt⟩)⟩
  have good := ((eq a (nu a an)).mp pa).resolve_left (fun bad => disj d (xd d dx) bad.1)
  exact ⟨a,fn0_of_function_l K ((ws a).mp good.2.1),good.2.2,closed a an good.2.1⟩

#print axioms gh_st_blend_strategies
end UltimateL.Intro.RankMarker
