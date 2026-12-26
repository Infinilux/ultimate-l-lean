import ColumnVpPrikryCanonicalVote
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrikryMasterTree / prikryMasterTree_m (F A T) in M :=
  ⟪∀s,s∈T↔s∈F∧∀u∈F,u⊆s→∀V,rd_entry0_sat_l(u,V,A)→s∈V⟫

include Z in
theorem prikry_master_tree {w F X U A B o : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : Cc_d w X U)
    (oe : ∀x,¬M.mem x o) (of' : M.mem o F)
    (af : M.IsSetFunctionFromTo J A F B)
    (tree : ∀u V,Rd_entry_d u V A→MathiasTree Z w F X U u V) :
    ∃T,PrikryMasterTree (M:=M) F A T ∧ MathiasTree Z w F X U o T := by
  obtainₛ T,tr := ⟪s∈F | ∀u∈F,u⊆s→∀V,rd_entry0_sat_l(u,V,A)→s∈V⟫
  refine ⟨T,tr,of',?_,?_,?_,?_⟩
  · apply (tr o).mpr
    refine ⟨of',?_⟩
    intro u uf uo V uv
    have eq : u=o := Z.1.eq_of_same_members _ _ (fun z=>⟨uo z,fun h=>(oe z h).elim⟩)
    subst u
    exact (tree o V uv).2.1
  · intro s st
    exact ⟨((tr s).mp st).1,.inr (fun z h=>(oe z h).elim)⟩
  · intro s st r rf rs
    apply (tr r).mpr
    refine ⟨rf,?_⟩
    intro u uf ur V uv
    exact (tree u V uv).2.2.2.1 s
      (((tr s).mp st).2 u uf (fun a au=>rs a (ur a au)) V uv) r rf rs
  · intro s st _
    obtain ⟨sf,read⟩ := (tr s).mp st
    obtain ⟨m,mw,fs⟩ := (space s).mp sf
    obtainₛ (point) H,hf,hr := ⟪n∈w ↦ C∈U | ∀x,x∈C↔x∈X ∧
      ∀u∈F,u⊆s→fn0_sat_l(n,X,u)→∀V,rd_entry0_sat_l(u,V,A)→
      ∃v∈V,v∈F∧fseq_end_sat_l(w,v,s,x)⟫ using J
    case value =>
      intro n nw
      obtainₛ C,cr := ⟪x∈X | ∀u∈F,u⊆s→fn0_sat_l(n,X,u)→∀V,rd_entry0_sat_l(u,V,A)→
        ∃v∈V,v∈F∧fseq_end_sat_l(w,v,s,x)⟫ using J
      have cu : M.mem C U := by
        by_cases yes : ∃u,M.mem u F∧M.MemberSubset u s∧Fn0_d n X u
        · obtain ⟨u,uf,us,un⟩ := yes
          obtain ⟨V,_,uv⟩ := af.2.2 u uf
          obtain ⟨D,du,dr⟩ := (tree u V uv).2.2.2.2 s (read u uf us V uv) us
          apply ult.1.2.2.1 D C du
          · intro x xd
            obtain ⟨xx,v,vv,vf,vs⟩ := (dr x).mp xd
            refine (cr x).mpr ⟨xx,?_⟩
            intro u' u'f u's u'n W uw
            have equ : u=u' := (show M.IsRestrictionOf J u s n from (ds_restrict_iff_l J (fn0_function_l K un) fs.1).mpr us).eq Z.1
              ((ds_restrict_iff_l J (fn0_function_l K u'n) fs.1).mpr u's)
            subst u'
            obtain rfl := af.1.2 u V W uv uw
            exact ⟨v,vv,vf,vs⟩
          · exact fun x xc=>((cr x).mp xc).1
        · have eq : C=X := Z.1.eq_of_same_members _ _ (fun x=>
            ⟨fun h=>((cr x).mp h).1,fun h=>(cr x).mpr ⟨h,fun u uf us un=>(yes ⟨u,uf,us,un⟩).elim⟩⟩)
          exact eq.symm ▸ ult.1.2.1
      exact ⟨C,cu,cr,fun D dr=>Z.1.eq_of_same_members _ _ (fun x=>(cr x).trans (dr x).symm)⟩
    obtainₛ J',jr := ⟪x∈X | ∀n∈w,∀C,rd_entry0_sat_l(n,C,H)→x∈C⟫
    have ju := cc_intersection_in_filter Z ult cc hf jr
    obtainₛ D,dr := ⟪x∈X | ∃v∈T,v∈F∧fseq_end_sat_l(w,v,s,x)⟫ using J
    have du := ult.1.2.2.1 J' D ju (fun x xj=>by
      obtain ⟨xx,all⟩ := (jr x).mp xj
      obtain ⟨v,vf,vs⟩ := arena_move_exists Z hw space mw fs xx
      refine (dr x).mpr ⟨xx,v,(tr v).mpr ⟨vf,?_⟩,vf,vs⟩
      intro u uf uv V uV
      rcases snoc_prefix_le Z hw space uf sf vf vs uv with us|eq
      · obtain ⟨n,nw,fn⟩ := (space u).mp uf
        obtain ⟨C,_,nc⟩ := hf.2.2 n nw
        obtain ⟨v',v'V,_,vs'⟩ := ((hr n C).mp nc).2 x |>.mp (all n nw C nc) |>.2 u uf us (fn0_of_function_l K fn) V uV
        exact (fseq_end_rebuild_l J Z.1 vs' vs) ▸ v'V
      · subst u
        exact (tree v V uV).2.1) (fun x xd=>((dr x).mp xd).1)
    exact ⟨D,du,dr⟩

#print axioms prikry_master_tree
end UltimateL.RouteCol
