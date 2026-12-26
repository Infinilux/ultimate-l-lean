import ColumnPrunedCellPacket

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.UBScaleSource
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 4000000

theorem pruned_ordinal_table_image {H C:N.Domain}
    (ord:∀i A,Rd_entry_d i A H→N.IsOrdinal i∧∀a,N.mem a A→N.IsOrdinal a)
    (tab:OrdinalTable W H C):
    OrdinalTable Z (e.map H) (e.map C):=by
  intro c
  constructor
  · intro cc
    obtain ⟨d,dc,rfl⟩:=(e.full C c).mp cc
    obtain ⟨i,A,a,iA,aA,code⟩:=(tab d).mp dc
    exact ⟨e.map i,e.map A,e.map a,(bool_entry_image Z W e).mp iA,e.mem.mpr aA,
      oc_pair_image_l W Z e.map e.inj e.full code⟩
  · rintro ⟨i,A,a,ia,aa,code⟩
    obtain ⟨i',A',ia',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full ia
    obtain ⟨a',a'A',rfl⟩:=(e.full A' a).mp aa
    obtain ⟨c',cc'⟩:=oc_pair_exists_l I W (ord i' A' ia').1 ((ord i' A' ia').2 a' a'A')
    have ce:=oc_pair_unique_l J Z code (oc_pair_image_l W Z e.map e.inj e.full cc')
    exact ce.symm ▸ e.mem.mpr ((tab c').mpr ⟨i',A',a',ia',a'A',cc'⟩)

theorem pruned_record_code_image {T C:N.Domain}
    {P:N.Domain→N.Domain→Prop} {Q:M.Domain→M.Domain→Prop}
    (rd:∀c,N.mem c C↔∃t,N.mem t T∧P t c)
    (tot:∀t,N.mem t T→∃c,P t c)
    (im:∀t c,P t c→Q (e.map t) (e.map c))
    (uniq:∀t c d,Q t c→Q t d→c=d):
    ∀c,M.mem c (e.map C)↔∃t,M.mem t (e.map T)∧Q t c:=by
  intro c
  constructor
  · intro cc
    obtain ⟨d,dc,rfl⟩:=(e.full C c).mp cc
    obtain ⟨t,tt,td⟩:=(rd d).mp dc
    exact ⟨e.map t,e.mem.mpr tt,im t d td⟩
  · rintro ⟨t,tt,tc⟩
    obtain ⟨a,atT,rfl⟩:=(e.full T t).mp tt
    obtain ⟨d,ad⟩:=tot a atT
    exact (uniq _ _ _ tc (im a d ad)).symm ▸ e.mem.mpr ((rd d).mpr ⟨a,atT,ad⟩)

theorem pruned_pair_typed_image {μ T:N.Domain} (ty:PairTyped (M:=N) μ T):
    PairTyped (M:=M) (e.map μ) (e.map T):=by
  intro t tt
  obtain ⟨p,pT,rfl⟩:=(e.full T t).mp tt
  obtain ⟨a,am,b,bm,ab⟩:=ty p pT
  exact ⟨e.map a,e.mem.mpr am,e.map b,e.mem.mpr bm,image_kpair_l e.map e.full ab⟩

include Z W in
theorem pruned_label_typed_image {w μ T:N.Domain} (ty:LabelTyped (M:=N) w μ T):
    LabelTyped (M:=M) (e.map w) (e.map μ) (e.map T):=by
  intro t tt
  obtain ⟨p,pt,rfl⟩:=(e.full T t).mp tt
  obtain ⟨a,am,s,as',n,nw,sf⟩:=ty p pt
  exact ⟨e.map a,e.mem.mpr am,e.map s,image_kpair_l e.map e.full as',e.map n,e.mem.mpr nw,
    fn0_of_function_l K (KP.kp_function_from_to_image_l k K e.map e.inj e.full (fn0_function_l k sf))⟩

include Z W in
theorem pruned_response_typed_image {w T:N.Domain} (ty:ResponseTyped (M:=N) w T):
    ResponseTyped (M:=M) (e.map w) (e.map T):=by
  intro t tt
  obtain ⟨p,pt,rfl⟩:=(e.full T t).mp tt
  obtain ⟨s,j,sj,⟨n,nw,sf⟩,a,aw,b,bw,ab⟩:=ty p pt
  exact ⟨e.map s,e.map j,image_kpair_l e.map e.full sj,⟨e.map n,e.mem.mpr nw,
    fn0_of_function_l K (KP.kp_function_from_to_image_l k K e.map e.inj e.full (fn0_function_l k sf))⟩,
    e.map a,e.mem.mpr aw,e.map b,e.mem.mpr bw,image_kpair_l e.map e.full ab⟩

/-- Actual upward preservation of the canonical ordinal record itself.
An HOD-selected finite packet remains the very same code. -/
theorem pruned_rank_packet_image {w μ A E C L h δ z O ce cl ch zs co H n S:N.Domain}
    (pk:RankPacket W w μ A E C L h δ z O ce cl ch zs co H n S):
    RankPacket Z (e.map w) (e.map μ) (e.map A) (e.map E) (e.map C) (e.map L) (e.map h) (e.map δ)
      (e.map z) (e.map O) (e.map ce) (e.map cl) (e.map ch) (e.map zs) (e.map co) (e.map H) (e.map n) (e.map S):=by
  obtain ⟨hw,oμ,nn,⟨hf,hd,ord,tab⟩,s0,s1,s2,s3,s4,s5,s6,s7,s8,ec,lc,hc,oc,et,lt,ht,ot,st⟩:=pk
  have imord a (oa:N.IsOrdinal a):M.IsOrdinal (e.map a):=(KP.kp_ord_image_l k K e.map e.inj e.full).mp oa
  have nh:=image_omega_kp_l e.map e.inj e.full W K hw
  have iord i A (ia:Rd_entry_d i A H):N.IsOrdinal i∧∀a,N.mem a A→N.IsOrdinal a:=
    ⟨((hw.isOrdinal k).mem (num_mem_l W.1 hw nn)).mem ((hd i).mpr ⟨A,ia⟩),ord i A ia⟩
  obtain ⟨Y,yr⟩:=ZF.exists_range_of_setFunction W I hf hd
  have hfn:N.IsSetFunctionFromTo I H n Y:=by
    refine ⟨hf,hd,?_⟩
    intro i ii
    obtain ⟨A,ia⟩:=(hd i).mp ii
    exact ⟨A,(yr A).mpr ⟨i,ia⟩,ia⟩
  have hi:=KP.kp_function_from_to_image_l k K e.map e.inj e.full hfn
  have ord' i A (ia:Rd_entry_d i A (e.map H)) a (aa:M.mem a A):M.IsOrdinal a:=by
    obtain ⟨i',A',ia',rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full ia
    obtain ⟨a',a'A',rfl⟩:=(e.full A' a).mp aa
    exact imord a' (ord i' A' ia' a' a'A')
  have slots (j:Nat) (B:N.Domain) (s:∃i,Num_d j i∧Rd_entry_d i B H):
      ∃i,Num_d j i∧Rd_entry_d i (e.map B) (e.map H):=by
    obtain ⟨i,ni,ib⟩:=s
    exact ⟨e.map i,image_num_l e.map e.inj e.full W.1 Z.1 ni,(bool_entry_image Z W e).mp ib⟩
  have ec':PairRelCode Z (e.map E) (e.map ce):=
    pruned_record_code_image e ec (pair_typed_total W oμ et) (fun _ _=>pair_record_image Z W e) (fun _ _ _=>pair_record_unique Z)
  have lc':LabelRelCode Z (e.map w) (e.map L) (e.map cl):=
    pruned_record_code_image e lc (label_typed_total W hw oμ lt) (fun _ _=>label_record_image Z W e hw) (fun _ _ _=>label_record_unique Z)
  have hc':PairRelCode Z (e.map h) (e.map ch):=
    pruned_record_code_image e hc (pair_typed_total W oμ ht) (fun _ _=>pair_record_image Z W e) (fun _ _ _=>pair_record_unique Z)
  have oc':ResponseRelCode Z (e.map w) (e.map O) (e.map co):=
    pruned_record_code_image e oc (response_typed_total W hw ot) (fun _ _=>response_record_image Z W e hw) (fun _ _ _=>response_record_unique Z)
  refine ⟨nh,imord μ oμ,image_num_l e.map e.inj e.full W.1 Z.1 nn,
    ⟨hi.1,hi.2.1,ord',pruned_ordinal_table_image Z W e iord tab⟩,
    slots 0 μ s0,slots 1 A s1,slots 2 C s2,slots 3 ce s3,slots 4 cl s4,slots 5 ch s5,
    slots 6 δ s6,slots 7 zs s7,slots 8 co s8,ec',lc',hc',oc',
    pruned_pair_typed_image e et,pruned_label_typed_image Z W e lt,
    pruned_pair_typed_image e ht,pruned_response_typed_image Z W e ot,?_⟩
  intro t
  constructor
  · intro tt
    obtain ⟨p,pz,rfl⟩:=(e.full zs t).mp tt
    exact congrArg e.map ((st p).mp pz)
  · rintro rfl
    exact e.mem.mpr ((st z).mpr rfl)

#print axioms pruned_rank_packet_image
end UltimateL.RouteCol
