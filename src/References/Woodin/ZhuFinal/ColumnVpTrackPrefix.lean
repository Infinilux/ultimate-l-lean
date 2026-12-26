import ColumnVpTrackLift
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate TrackPrefixAgree / trackPrefixAgree_m (k x y) in M :=
  ⟪∀i∈k,∀a b,rd_entry0_sat_l(i,a,x)→rd_entry0_sat_l(i,b,y)→a=b⟫
include Z in
theorem track_lift_prefix {w Q B J σ T x x' u u' r r' k : M.Domain}
    (hw : M.IsOmega w) (code : TwoTrackCode Z w Q B)
    (_space : Fseq_space_d I w w T) (sig : M.IsSetFunctionFromTo I σ T w)
    (xf : M.IsSetFunctionFromTo I x w w) (_x'f : M.IsSetFunctionFromTo I x' w w)
    (uf : M.IsSetFunctionFromTo I u w w) (_u'f : M.IsSetFunctionFromTo I u' w w)
    (rf : M.IsSetFunctionFromTo I r w w) (r'f : M.IsSetFunctionFromTo I r' w w)
    (ko : M.MemberSubset k w) (kr : M.IsOrdinal k)
    (xa : TrackPrefixAgree (M:=M) k x x') (ua : TrackPrefixAgree (M:=M) k u u')
    (one : TwoTrackLift (M:=M) w B J σ x u r)
    (two : TwoTrackLift (M:=M) w B J σ x' u' r') : TrackPrefixAgree (M:=M) k r r' := by
  intro n nk a b na nb
  by_cases eq : a=b
  · exact eq ▸ fun _=>Iff.rfl
  · exfalso
    obtainₛ D,dr := ⟪i∈k | ∃a b,rd_entry0_sat_l(i,a,r)∧rd_entry0_sat_l(i,b,r')∧a≠b⟫
    obtain ⟨m,md,minimal⟩ := KP.mem_minimal_exists_d K ⟨n,(dr n).mpr ⟨nk,a,b,na,nb,eq⟩⟩
    obtain ⟨mk,c,d,mc,md',cd⟩ := (dr m).mp md
    have mw := ko m mk
    obtain ⟨h,hf,hr,_⟩ := ds_prefix_l I Z hw rf mw
    obtain ⟨h',h'f,h'r',_⟩ := ds_prefix_l I Z hw r'f mw
    have same : h=h' := by
      apply (fn0_of_function_l K hf).ext_l Z.1 (fn0_of_function_l K h'f)
      intro i im
      obtain ⟨v,_,iv⟩ := hf.2.2 i im
      obtain ⟨v',_,iv'⟩ := h'f.2.2 i im
      have vi : Rd_entry_d i v r := ((hr.2 i v).mp iv).2
      have vi' : Rd_entry_d i v' r' := ((h'r'.2 i v').mp iv').2
      have eq' : v=v' := by
        by_cases eq' : v=v'
        · exact eq'
        · exact (minimal i ((dr i).mpr ⟨kr.transitive m mk i im,v,v',vi,vi',eq'⟩) im).elim
      exact ⟨v,iv,eq'.symm ▸ iv'⟩
    subst h'
    have reply := one m mw h (fn0_of_function_l K hf) ((ds_restrict_iff_l I hf rf.1).mp hr) c mc
    obtain ⟨xv,mx,left|right⟩ := two m mw h (fn0_of_function_l K h'f) ((ds_restrict_iff_l I h'f r'f.1).mp h'r') d md'
    · obtain ⟨xv',_,mx'⟩ := xf.2.2 m mw
      obtain rfl := Z.1.eq_of_same_members _ _ (xa m mk xv' xv mx' mx)
      exact cd (lift_reply_unique Z code sig xf uf reply ⟨xv',mx',.inl left⟩)
    · obtain ⟨xv',_,mx'⟩ := xf.2.2 m mw
      obtain rfl := Z.1.eq_of_same_members _ _ (xa m mk xv' xv mx' mx)
      obtain ⟨nj,z,mz,hit⟩ := right
      obtain ⟨z',_,mz'⟩ := uf.2.2 m mw
      obtain rfl := Z.1.eq_of_same_members _ _ (ua m mk z' z mz' mz)
      exact cd (lift_reply_unique Z code sig xf uf reply ⟨xv',mx',.inr ⟨nj,z',mz',hit⟩⟩)

#print axioms track_lift_prefix
end UltimateL.RouteCol
