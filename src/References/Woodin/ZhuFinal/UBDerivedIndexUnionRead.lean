import UBDerivedProbeSignedTables
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 4000000

def VpIndexUnionRead (d F H U:M.Domain):Prop:=
  ∀p,M.mem p U↔M.mem p F∧∃α T,Rd_entry_d α T H∧Steel_mark_d α p∧
    ∃q,M.mem q T∧Fseq_recode_d I d p q
include Z in
theorem vp_index_union_read {d F H U:M.Domain}
    (old:∀p,M.mem p U↔∃α T S,Rd_entry_d α T H∧VpIndexTagged Z d F α T S∧M.mem p S):
    VpIndexUnionRead Z d F H U:=by
  intro p
  refine (old p).trans ⟨?_,?_⟩
  · rintro ⟨α,T,S,aT,tag,ps⟩
    obtain ⟨pf,mark,q,qt,rec⟩:=(tag p).mp ps
    exact ⟨pf,α,T,aT,mark,q,qt,rec⟩
  · rintro ⟨pf,α,T,aT,mark,q,qt,rec⟩
    obtain ⟨S,tag⟩:=vp_index_tagged_exists Z d F α T
    exact ⟨α,T,S,aT,tag,(tag p).mpr ⟨pf,mark,q,qt,rec⟩⟩

variable {N:Structure.{0}} (ZN:N.Models ZF)(e:FullMap M N)
local_alias "J"=>kp_pair_l (ZF.modelsKP ZN)

include Z ZN in
theorem vp_index_mark_image {α p:M.Domain}:Steel_mark_d α p↔Steel_mark_d (e.map α) (e.map p):=by
  constructor
  · intro mark v vp
    obtain ⟨u,up,rfl⟩:=(e.full p v).mp vp
    obtain ⟨i,l,a,b,w,il,al,tb⟩:=mark u up
    exact ⟨e.map i,e.map l,e.map a,e.map b,e.map w,image_kpair_l e.map e.full il,
      image_kpair_l e.map e.full al,image_kpair_l e.map e.full tb⟩
  · intro mark v vp
    obtain ⟨i,l,a,b,w,il,al,tb⟩:=mark (e.map v) (e.mem.mpr vp)
    obtain ⟨i',l',il',rfl,rfl⟩:=image_kpair_pull_l K ZN.1 e.map e.inj e.full il
    obtain ⟨a',w',al',rfl,rfl⟩:=image_kpair_pull_l K ZN.1 e.map e.inj e.full al
    obtain ⟨α',b',tb',eq,rfl⟩:=image_kpair_pull_l K ZN.1 e.map e.inj e.full tb
    exact ⟨i',l',a',b',w',il',al',e.inj eq ▸ tb'⟩

include Z ZN in
theorem vp_index_union_read_image {w X Y d F H U:M.Domain}
    (fd:M.IsSetFunctionFromTo I d X Y)(space:Fseq_space_d I w X F)
    (read:VpIndexUnionRead Z d F H U):
    VpIndexUnionRead ZN (e.map d) (e.map F) (e.map H) (e.map U):=by
  intro p
  constructor
  · intro pu
    obtain ⟨p₀,pp,rfl⟩:=(e.full U p).mp pu
    obtain ⟨pf,α,T,aT,mark,q,qt,rec⟩:=(read p₀).mp pp
    obtain ⟨n,nw,fp⟩:=(space p₀).mp pf
    exact ⟨e.mem.mpr pf,e.map α,e.map T,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZN.1 α T H).mp aT,
      (vp_index_mark_image Z ZN e).mp mark,e.map q,e.mem.mpr qt,image_fseq_recode_l Z ZN e.map e.inj e.full fd fp rec⟩
  · rintro ⟨pf,α,T,aT,mark,q,qt,rec⟩
    obtain ⟨p₀,pF,rfl⟩:=(e.full F p).mp pf
    obtain ⟨α₀,T₀,aT₀,rfl,rfl⟩:=image_entry_pull_l K ZN.1 e.map e.inj e.full aT
    obtain ⟨q₀,qT,rfl⟩:=(e.full T₀ q).mp qt
    obtain ⟨n,nw,fp⟩:=(space p₀).mp pF
    obtain ⟨v,vf,pv⟩:=ZF.fseq_compose_l I Z fd fp
    have eq: e.map v=e.map q₀:=(image_fseq_recode_l Z ZN e.map e.inj e.full fd fp pv).unique_l J ZN.1 rec
    exact e.mem.mpr ((read p₀).mpr ⟨pF,α₀,T₀,aT₀,(vp_index_mark_image Z ZN e).mpr mark,q₀,qT,e.inj eq ▸ pv⟩)

include Z in
theorem vp_index_union_projection_read {w A Γ tags P Y X G F B H d U:M.Domain}
    (hw:M.IsOmega w)(hf:M.IsSetFunctionFromTo I H tags B)
    (prod:M.IsCartesianProduct I P tags Γ)(alphabet:M.IsCartesianProduct I Y A P)
    (letters:M.IsCartesianProduct I X A Γ)
    (big:Fseq_space_d I w Y F)(small:Fseq_space_d I w X G)(drop:Tv_drop_d I Y X d)
    (old:∀α T,Rd_entry_d α T H→Tree_d G T)(read:VpIndexUnionRead Z d F H U):
    ∀x,Tp_projection_d I w A Y F U x↔∃α T,Rd_entry_d α T H∧Tp_projection_d I w A X G T x:=by
  obtain ⟨U',ut,ur,proj⟩:=vp_indexed_tree_union Z hw hf prod alphabet letters big small drop old
  have same:=Z.1.eq_of_same_members U U' fun p=>(read p).trans ((vp_index_union_read Z ur) p).symm
  exact same.symm ▸ proj

#print axioms vp_index_union_read
#print axioms vp_index_union_read_image
#print axioms vp_index_union_projection_read
end UltimateL.HODSeat.RelativeDegree.Vopenka
