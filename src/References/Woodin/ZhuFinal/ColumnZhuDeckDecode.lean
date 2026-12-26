import ColumnZhuOriginalGoodSource
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

/-- The invariant ordinal packet has four non-moving rows: alphabet
ordinal, node table, pairing table, and the literal one digit.
Repeated canonical pair packets give a fixed finite decoder. -/
set_predicate ZhuDeckRows / zhuDeckRows_m (A Λ U B one) in M using Z :=
  ⟪∃S k l m,VpPairPacket(A,S,k)∧VpPairPacket(k,Λ,l)∧VpPairPacket(l,U,m)∧VpPairPacket(m,B,one)⟫

set_predicate ZhuDeckTree / zhuDeckTree_m (w U F T) in M using Z :=
  ⟪∀s,s∈T↔s∈F∧∃c∈U,ZhuNestedNode(w,s,c)⟫

set_predicate ZhuDeckNP / zhuDeckNP_m (w B NP) in M using Z,Z.1 :=
  ⟪(∀p∈NP,∃i∈w,∃j∈w,∃v∈w,∃q,kpair0_sat_l(p,q,v)∧kpair0_sat_l(q,i,j))∧
    ∀p,p∈NP↔∃c∈B,ZhuNpairRecord(p,c)⟫

set_predicate ZhuDeckMaps / zhuDeckMaps_m (w C cr cd) in M using Z,Z.1 :=
  ⟪Fn0_d(C,w,cr)∧Fn0_d(C,w,cd)∧
    (∀v r,rd_entry0_sat_l(v,r,cr)↔v∈C∧ZhuGlobalCertR(v,r))∧
    ∀v d,rd_entry0_sat_l(v,d,cd)↔v∈C∧ZhuGlobalCertD(v,d)⟫

set_predicate ZhuDeckDecode / zhuDeckDecode_m (A w Λ P Q C F T NP one cr cd) in M using Z,J,Z.1,K :=
  ⟪∃U B,ZhuDeckRows(A,Λ,U,B,one)∧Formula.satisfies_isOmega_iff(w)∧KP.ord0_sat_l(Λ)∧
    Formula.satisfies_isCartesianProduct_iff(P,w,Λ)∧Formula.satisfies_isCartesianProduct_iff(Q,w,P)∧
    Formula.satisfies_isCartesianProduct_iff(C,w,Q)∧Fseq_space_d(w,C,F)∧
    ZhuDeckTree(w,U,F,T)∧ZhuDeckNP(w,B,NP)∧ZhuDeckMaps(w,C,cr,cd)⟫

noncomputable def zhuDeckDecode12:Formula 1 12:=
  zhuDeckDecode_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11)
theorem zhuDeckDecode12_closed:zhuDeckDecode12.FreeClosed:=
  zhuDeckDecode_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

include Z in
theorem zhuDeckDecode12_read (ρ:Env M 12):Formula.satisfies ρ zhuDeckDecode12↔
    ZhuDeckDecode Z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5)
      (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) (ρ.bound 9) (ρ.bound 10) (ρ.bound 11):=by
  exact zhuDeckDecode_sat_l Z ρ ..

include Z in
theorem zhu_deck_rows_unique {A Λ U B one Λ' U' B' one':M.Domain}
    (p:ZhuDeckRows Z A Λ U B one)(q:ZhuDeckRows Z A Λ' U' B' one'):
    Λ=Λ'∧U=U'∧B=B'∧one=one':=by
  obtain ⟨S,k,l,m,p,pk,pl,pm⟩:=p
  obtain ⟨S',k',l',m',q,qk,ql,qm⟩:=q
  obtain ⟨_,rfl⟩:=vp_pair_packet_rows Z p q
  obtain ⟨rfl,rfl⟩:=vp_pair_packet_rows Z pk qk
  obtain ⟨rfl,rfl⟩:=vp_pair_packet_rows Z pl ql
  obtain ⟨rfl,rfl⟩:=vp_pair_packet_rows Z pm qm
  exact ⟨rfl,rfl,rfl,rfl⟩

include Z in
theorem zhu_deck_decode_unique {A w Λ P Q C F T NP one cr cd w' Λ' P' Q' C' F' T' NP' one' cr' cd':M.Domain}
    (p:ZhuDeckDecode Z A w Λ P Q C F T NP one cr cd)
    (q:ZhuDeckDecode Z A w' Λ' P' Q' C' F' T' NP' one' cr' cd'):
    w=w'∧Λ=Λ'∧P=P'∧Q=Q'∧C=C'∧F=F'∧T=T'∧NP=NP'∧one=one'∧cr=cr'∧cd=cd':=by
  obtain ⟨U,B,pr,hw,ol,pp,qp,cp,fs,tr,nr,maps⟩:=p
  obtain ⟨U',B',qr,hw',ol',pp',qp',cp',fs',tr',nr',maps'⟩:=q
  obtain rfl:=hw.eq_l Z.1 hw'
  obtain ⟨rfl,rfl,rfl,rfl⟩:=zhu_deck_rows_unique Z pr qr
  obtain rfl:P=P':=Z.1.eq_of_same_members _ _ fun a=>(pp a).trans (pp' a).symm
  obtain rfl:Q=Q':=Z.1.eq_of_same_members _ _ fun a=>(qp a).trans (qp' a).symm
  obtain rfl:C=C':=Z.1.eq_of_same_members _ _ fun a=>(cp a).trans (cp' a).symm
  obtain rfl:F=F':=Z.1.eq_of_same_members _ _ fun a=>(fs a).trans (fs' a).symm
  obtain rfl:T=T':=Z.1.eq_of_same_members _ _ fun a=>(tr a).trans (tr' a).symm
  obtain rfl:NP=NP':=Z.1.eq_of_same_members _ _ fun a=>(nr.2 a).trans (nr'.2 a).symm
  obtain ⟨rf,df,rr,dr⟩:=maps
  obtain ⟨rf',df',rr',dr'⟩:=maps'
  have fr:ZhuGlobalCertFrame Z w Λ P Q C cr cd:=⟨pp,qp,cp,fn0_function_l K rf,fn0_function_l K df,rr,dr⟩
  have fr':ZhuGlobalCertFrame Z w Λ P Q C cr' cd':=⟨pp,qp,cp,fn0_function_l K rf',fn0_function_l K df',rr',dr'⟩
  obtain ⟨rfl,rfl⟩:=zhu_frame_maps_unique Z fr fr'
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

include Z in
/-- Build the ordinal-only deck code before the positive generic;
the genuine maximal real domain remains unchanged on a cone. -/
theorem zhu_deck_augment {w R z S Λ P Q C F T NP one cr cd:M.Domain}
    (real:Baire_d J w R)(so:∀a,M.mem a S→M.IsOrdinal a)
    (max:∀P,(∀a,M.mem a P→M.IsOrdinal a)→∃c,M.mem c R∧∀x,M.mem x R→
      RelLe (M:=M) z c x→RelativeIncl (M:=M) R P S x)
    (ol:M.IsOrdinal Λ)(frame:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (fs:Fseq_space_d J w C F)(tree:Tree_d F T)(np:Npair_d J w NP)(ow:M.mem one w):
    ∃A c,(∀a,M.mem a A→M.IsOrdinal a)∧M.mem c R∧
      ZhuDeckDecode Z A w Λ P Q C F T NP one cr cd∧
      (∀x V,Seed (M:=M) A x V→La_d V S)∧
      (∀x,M.mem x R→RelLe (M:=M) z c x→∀r,M.mem r R→(RelLe A r x↔RelLe S r x))∧
      ∀P,(∀a,M.mem a P→M.IsOrdinal a)→∃d,M.mem d R∧∀x,M.mem x R→
        RelLe (M:=M) z d x→RelativeIncl (M:=M) R P A x:=by
  obtain ⟨U,uo,uc⟩:=zhu_nested_tree_code Z real.1 ol frame.pairP frame.pairQ frame.pairC fs tree.1
  obtain ⟨B,bo,bc⟩:=zhu_npair_code Z real.1 np
  obtain ⟨m,mo,mp⟩:=zhu_arbitrary_ordinal_pair Z real.1 bo
    (fun a ao=>((real.1.isOrdinal K).mem ow).mem ao)
  obtain ⟨l,lo,lp⟩:=zhu_arbitrary_ordinal_pair Z real.1 uo mo
  obtain ⟨k,ko,kp⟩:=zhu_arbitrary_ordinal_pair Z real.1 (fun a aa=>ol.mem aa) lo
  obtain ⟨A,c,ao,ap,crR,lc,cone⟩:=zhu_maximal_augment Z real so ko max
  have tr:ZhuDeckTree Z w U F T:=by
    intro s
    constructor
    · intro st
      obtain ⟨d,sd⟩:=zhu_nested_node_exists Z real.1 ol frame.pairP frame.pairQ frame.pairC fs (tree.1 s st)
      exact ⟨tree.1 s st,d,(uc d).mpr ⟨s,st,sd⟩,sd⟩
    · rintro ⟨sf,d,du,sd⟩
      obtain ⟨s',st',s'd⟩:=(uc d).mp du
      obtain ⟨n,nw,fn⟩:=(fs s).mp sf
      obtain ⟨m,mw,fn'⟩:=(fs s').mp (tree.1 s' st')
      exact (zhu_nested_node_injective Z real.1 fn'.1 fn.1 s'd sd) ▸ st'
  have nr:ZhuDeckNP Z w B NP:=by
    have np':=np
    obtain ⟨D,dp,db⟩:=np'
    obtainₛ E,ep:=⟪D×w⟫ using J
    refine ⟨?_,?_⟩
    · intro p pn
      obtain ⟨q,v,pq⟩:=db.1.1.1.1 p pn
      have qv:Rd_entry_d q v NP:=⟨p,pq,pn⟩
      obtain ⟨i,iw,j,jw,qij⟩:=(dp q).mp (db.1.1.input_mem_of_pairMember qv)
      exact ⟨i,iw,j,jw,v,db.1.1.output_mem_of_pairMember qv,q,pq,qij⟩
    intro p
    constructor
    · intro pn
      obtain ⟨d,v,pdv⟩:=db.1.1.1.1 p pn
      have dv:Rd_entry_d d v NP:=⟨p,pdv,pn⟩
      have pe:M.mem p E:=(ep p).mpr ⟨d,db.1.1.input_mem_of_pairMember dv,v,db.1.1.output_mem_of_pairMember dv,pdv⟩
      obtain ⟨c,pc⟩:=zhu_npair_record_exists Z real.1 dp ep pe
      exact ⟨c,(bc c).mpr ⟨p,pn,pc⟩,pc⟩
    · rintro ⟨c,cb,pc⟩
      obtain ⟨q,qn,qc⟩:=(bc c).mp cb
      exact (zhu_npair_record_injective Z qc pc) ▸ qn
  refine ⟨A,c,ao,crR,⟨U,B,⟨S,k,l,m,ap,kp,lp,mp⟩,real.1,ol,frame.pairP,frame.pairQ,frame.pairC,
    fs,tr,nr,fn0_of_function_l K frame.rFn,fn0_of_function_l K frame.dFn,frame.rRead,frame.dRead⟩,
    fun x V sv=>(lc x V sv).1,cone,?_⟩
  intro B₀ bo₀
  obtain ⟨d,dr,ad⟩:=max B₀ bo₀
  refine ⟨d,dr,fun x xr dx y yr by' =>?_⟩
  have sy:=ad x xr dx y yr by'
  obtain ⟨U₀,su⟩:=seed_exists Z S x
  obtain ⟨V,sv⟩:=seed_exists Z A x
  exact (rel_le_seed Z sv).mpr (seed_mono_both Z su (lc x V sv).1
    (sv.contains_right Z) sv.transitive ((rel_le_seed Z su).mp sy))

#print axioms zhu_deck_decode_unique
#print axioms zhu_deck_augment
end UltimateL.RouteCol
