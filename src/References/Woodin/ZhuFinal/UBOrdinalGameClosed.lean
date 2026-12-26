import UBOrdinalGameRun
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
/-- Gale--Stewart closed-game determinacy in ZF for an actual
nonempty ordinal alphabet, arbitrary internal turn schedule.
No internal choice, DC, or external standardness assumptions. -/
theorem ordinal_tree_det {w X F J V W T a : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w X F)
    (runs : M.IsFunctionSpace I V w X) (body : Body_d F V T W)
    (oX : M.IsOrdinal X) (aX : M.mem a X) :
    Cg_det_d I w X F J V W := by
  classical
  obtain ⟨E,B,U,Q,H,r,attr,er,br,ur⟩ := make_ordinal_arena Z hw space (J:=J) (T:=T)
  obtain ⟨σ,sf,policy⟩ := ordinal_policy Z (J:=J) hw space oX aX attr er
  obtain ⟨e,empty,ew⟩ := hw.1.1
  have eF := (space e).mpr ⟨e,ew,ds_empty_fun_l I empty⟩
  by_cases root : M.mem e Q
  · refine .inr ⟨σ,sf,fun f fV follow win=>?_⟩
    have ff := (runs f).mp fV
    have noBad s (sF : M.mem s F) (sub : M.MemberSubset s f) : ¬ M.mem s B :=
      fun sb=>((br s).mp sb).2 (((body f).mp win).2 s sF sub)
    have inside := ordinal_run_inside Z hw space attr er ur policy empty root ff follow noBad
    obtainₛ D,cut := ⟪i ∈ H | ∃ s ∈ F, s ⊆ f ∧ rd_entry0_sat_l(s,i,r)⟫
    obtain ⟨i,iH,ei⟩ := attr.rank.2.2 e root
    obtain ⟨j,jD,min⟩ := KP.mem_minimal_exists_d K ⟨i,(cut i).mpr ⟨iH,e,eF,fun p hp=>(empty p hp).elim,ei⟩⟩
    obtain ⟨jH,s,sF,sf',sj⟩ := (cut j).mp jD
    obtain ⟨n,nw,ss⟩ := (space s).mp sF
    obtain ⟨m,next,mw⟩ := hw.1.2 n nw
    obtain ⟨t,tf,tr,_⟩ := ds_prefix_l I Z hw ff mw
    have tF := (space t).mpr ⟨m,mw,tf⟩
    have sub := (ds_restrict_iff_l I tf ff.1).mp tr
    have sr := (ds_restrict_iff_l I ss ff.1).mpr sf'
    obtain ⟨x,xX,nx⟩ := ff.2.2 n nw
    have endt := run_step Z hw ff mw next tf sub ss sr nx
    have st := (er s t).mpr ⟨sF,tF,x,xX,endt⟩
    have tq := inside t tF sub
    have sq := attr.rank.input_mem_of_pairMember sj
    obtain ⟨k,kH,tk⟩ := attr.rank.2.2 t tq
    have rank : M.mem k j := by
      by_cases turn : M.mem n J
      · have nu : ¬ M.mem s U := fun h=>(arena_turn Z hw space ur nw sF ss).mp h turn
        exact (attr.closedInside s sq (noBad s sF sf') nu t tF st).2 j k sj tk
      · have su := (arena_turn Z hw space ur nw sF ss).mpr turn
        exact ((policy s x (follow n nw turn s sr x nx)).2 ⟨sq,su,noBad s sF sf'⟩ t tF endt).2 j k sj tk
    exact min k ((cut k).mpr ⟨kH,t,tF,sub,tk⟩) rank
  · refine .inl ⟨σ,sf,fun f fV follow=>?_⟩
    have ff := (runs f).mp fV
    have out := ordinal_run_outside Z hw space attr er ur policy empty root ff follow
    refine (body f).mpr ⟨fV,fun s sF sub=>Classical.byContradiction fun bad=>?_⟩
    exact out s sF sub (attr.includesBad s sF ((br s).mpr ⟨sF,bad⟩))

#print axioms ordinal_tree_det
end UltimateL.HODSeat.UBScaleSource
