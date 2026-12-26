import ColumnZhuPositiveOperations
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 3500000
private set_predicate Tp_fork_d / tp_fork_m (C w p) in M :=
  ⟪∃ a b s r, kpair0_sat_l(w,a,s) ∧ kpair0_sat_l(s,b,r) ∧ kpair0_sat_l(p,a,b) ∧ p ∈ C⟫

private theoremₛ tp_fork_map_l {A Γ Λ D B C}
    (supports : M.IsCartesianProduct I D Γ Λ)
    (prod : M.IsCartesianProduct I B A D) (target : M.IsCartesianProduct I C A Γ) :
    ∃ g, M.IsSetFunctionFromTo I g B C ∧ ∀ w p, Rd_entry_d w p g ↔ M.mem w B ∧ Tp_fork_d C w p := by
  obtainₛ g, fg, read := ⟪w ∈ B ↦ p ∈ C | Tp_fork_d(C, w, p)⟫ using I
  case total =>
    intro w wB
    obtain_dep ⟨a,aA,s,sD,ws⟩ := (prod w).mp wB
    obtain_dep ⟨b,bΓ,r,_,sr⟩ := (supports s).mp sD
    obtain_dep ⟨p,ap⟩ := (I).total a b
    exact ⟨p,⟨a,b,s,r,ws,sr,ap,(target p).mpr ⟨a,aA,b,bΓ,ap⟩⟩⟩
  case unique =>
    intro w _ p p' h h'
    obtain_dep ⟨a,b,s,r,ws,sr,pab,_⟩ := h
    obtain_dep ⟨a',b',s',r',ws',sr',pab',_⟩ := h'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ws ws'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sr sr'
    balance [kpair_unique_l, Z.1]
  case bound =>
    intro w p _ h
    obtain_dep ⟨_,_,_,_,_,_,_,hp⟩ := h
    exact hp
  exact ⟨g,fg,read⟩

private set_predicate Tp_fork_right_d / tp_fork_right_m (C w p) in M :=
  ⟪∃ a b s r, kpair0_sat_l(w,a,s) ∧ kpair0_sat_l(s,b,r) ∧ kpair0_sat_l(p,a,r) ∧ p ∈ C⟫

private theoremₛ tp_fork_right_map_l {A Γ Λ D B C}
    (supports prod) (target : M.IsCartesianProduct I C A Λ) :
    ∃ g, M.IsSetFunctionFromTo I g B C ∧ ∀ w p, Rd_entry_d w p g ↔ M.mem w B ∧ Tp_fork_right_d C w p := by
  obtainₛ g, fg, read := ⟪w ∈ B ↦ p ∈ C | Tp_fork_right_d(C, w, p)⟫ using I
  case total =>
    intro w wB
    obtain_dep ⟨a,aA,s,sD,ws⟩ := (prod w).mp wB
    obtain_dep ⟨b,_,r,rΛ,sr⟩ := (supports s).mp sD
    obtain_dep ⟨p,ap⟩ := (I).total a r
    exact ⟨p,⟨a,b,s,r,ws,sr,ap,(target p).mpr ⟨a,aA,r,rΛ,ap⟩⟩⟩
  case unique =>
    intro w _ p p' h h'
    obtain_dep ⟨a,b,s,r,ws,sr,pab,_⟩ := h
    obtain_dep ⟨a',b',s',r',ws',sr',pab',_⟩ := h'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ws ws'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M sr sr'
    balance [kpair_unique_l, Z.1]
  case bound =>
    intro w p _ h
    obtain_dep ⟨_,_,_,_,_,_,_,hp⟩ := h
    exact hp
  exact ⟨g,fg,read⟩

private theoremₛ tp_zip_decode_l {ω Γ Λ D w} (prod : M.IsCartesianProduct I D Γ Λ)
    (fw : Fn0_d ω D w) :
    ∃ u v, Fn0_d ω Γ u ∧ Fn0_d ω Λ v ∧ Td_zip_d u v w := by
  obtain_dep ⟨f,g,ff,fg,read⟩ := cl_pair_maps_l Z prod
  obtain_dep ⟨u,fu,wu⟩ := ZF.fseq_compose_l I Z ff (fn0_function_l K fw)
  obtain_dep ⟨v,fv,wv⟩ := ZF.fseq_compose_l I Z fg (fn0_function_l K fw)
  exact ⟨u,v,fn0_of_function_l K fu,fn0_of_function_l K fv,
    by balance [td_zip_of_recode_l, fn0_function_l]⟩

private theoremₛ tp_fork_recode_l {ω Γ Λ D Y C f g x u v s w p q}
    (ff : M.IsSetFunctionFromTo I f Y C) (fg : M.IsSetFunctionFromTo I g Y D)
    (read : ∀ w a s b c p q, M.mem w Y → KPair_d M w a s → KPair_d M s b c →
      KPair_d M p a b → KPair_d M q a c → Rd_entry_d w p f ∧ Rd_entry_d w q g)
    (fw : Fn0_d ω Y w) (fu : Fn0_d ω Γ u) (fv : Fn0_d ω Λ v)
    (fp : M.IsSetRelation I p) (fq : M.IsSetRelation I q)
    (xsw : Td_zip_d x s w) (uvs : Td_zip_d u v s) (xup : Td_zip_d x u p) (xvq : Td_zip_d x v q) :
    Fseq_recode_d I f w p ∧ Fseq_recode_d I g w q := by
  refine ⟨⟨fp,fun i p' => ⟨?_,?_⟩⟩,⟨fq,fun i q' => ⟨?_,?_⟩⟩⟩
  · intro ip
    obtain_dep ⟨a,b,ia,ib,ab⟩ := (xup i p').mp ip
    obtain_dep ⟨c,_,ic⟩ := fv.2.1 i (fu.bound_l ib).1
    obtain_dep ⟨s',sb⟩ := (I).total b c
    obtain_dep ⟨w',wa⟩ := (I).total a s'
    obtain_dep ⟨q',ac⟩ := (I).total a c
    have iw := (xsw i w').mpr ⟨a,s',ia,(uvs i s').mpr ⟨b,c,ib,ic,sb⟩,wa⟩
    exact ⟨w',iw,(read w' a s' b c p' q' (fw.bound_l iw).2 wa sb ab ac).1⟩
  · rintro ⟨w',iw,wp⟩
    obtain_dep ⟨a,s',ia,is,wa⟩ := (xsw i w').mp iw
    obtain_dep ⟨b,c,ib,ic,sb⟩ := (uvs i s').mp is
    obtain ⟨p₀,ab⟩ := (I).total a b
    obtain ⟨q₀,ac⟩ := (I).total a c
    have eq := ff.1.2 w' p₀ p' (read w' a s' b c p₀ q₀ (fw.bound_l iw).2 wa sb ab ac).1 wp
    exact eq ▸ (xup i p₀).mpr ⟨a,b,ia,ib,ab⟩
  · intro iq
    obtain_dep ⟨a,c,ia,ic,ac⟩ := (xvq i q').mp iq
    obtain_dep ⟨b,_,ib⟩ := fu.2.1 i (fv.bound_l ic).1
    obtain_dep ⟨s',sb⟩ := (I).total b c
    obtain_dep ⟨w',wa⟩ := (I).total a s'
    obtain_dep ⟨p',ab⟩ := (I).total a b
    have iw := (xsw i w').mpr ⟨a,s',ia,(uvs i s').mpr ⟨b,c,ib,ic,sb⟩,wa⟩
    exact ⟨w',iw,(read w' a s' b c p' q' (fw.bound_l iw).2 wa sb ab ac).2⟩
  · rintro ⟨w',iw,wq⟩
    obtain_dep ⟨a,s',ia,is,wa⟩ := (xsw i w').mp iw
    obtain_dep ⟨b,c,ib,ic,sb⟩ := (uvs i s').mp is
    obtain ⟨p₀,ab⟩ := (I).total a b
    obtain ⟨q₀,ac⟩ := (I).total a c
    have eq := fg.1.2 w' q₀ q' (read w' a s' b c p₀ q₀ (fw.bound_l iw).2 wa sb ab ac).2 wq
    exact eq ▸ (xvq i q₀).mpr ⟨a,c,ia,ic,ac⟩

private theoremₛ tp_inter_read_l {ω A Γ Λ D Y C L H F G T S f g U V W x}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Y A Γ) (pair' : M.IsCartesianProduct I C A Λ)
    (supports) (prod : M.IsCartesianProduct I L A D)
    (space : Fseq_space_d I ω L H) (ws : Fseq_space_d I ω Y F) (ws' : Fseq_space_d I ω C G)
    (ff : M.IsSetFunctionFromTo I f L Y) (fg : M.IsSetFunctionFromTo I g L C)
    (read : ∀ w a s b c p q, M.mem w L → KPair_d M w a s → KPair_d M s b c →
      KPair_d M p a b → KPair_d M q a c → Rd_entry_d w p f ∧ Rd_entry_d w q g)
    (pu : Tr_pull_d I f H T U) (pv : Tr_pull_d I g H S V)
    (iv : ∀ w, M.mem w W ↔ M.mem w U ∧ M.mem w V) :
    Tp_projection_d I ω A L H W x ↔
      Tp_projection_d I ω A Y F T x ∧ Tp_projection_d I ω A C G S x := by
  have reflect {s w u v p q : M.Domain}
      (fw : Fn0_d ω L w) (fu : Fn0_d ω Γ u) (fv : Fn0_d ω Λ v)
      (fp : Fn0_d ω Y p) (fq : Fn0_d ω C q)
      (xsw : Td_zip_d x s w) (uvs : Td_zip_d u v s) (xup : Td_zip_d x u p) (xvq : Td_zip_d x v q) :
      Branch_d H W w ↔ Branch_d F T p ∧ Branch_d G S q := by
    obtain_dep ⟨wp,wq⟩ := tp_fork_recode_l Z ff fg read fw fu fv (fn0_function_l K fp).1.1 (fn0_function_l K fq).1.1
      xsw uvs xup xvq
    exact (tree_inter_branch_l iv).trans (and_congr
      (pu.branch_l I Z hw ff space ws (fn0_function_l K fw) wp)
      (pv.branch_l I Z hw fg space ws' (fn0_function_l K fw) wq))
  constructor
  · intro h
    have fx := fn0_of_function_l K (h.elim fun _ h => h.2.2.1)
    obtain_dep ⟨s,w,fs,fw,xsw,bw⟩ := (tp_zip_branch_l Z prod fx).mp h
    obtain_dep ⟨u,v,fu,fv,uvs⟩ := tp_zip_decode_l Z supports fs
    obtain_dep ⟨p,fp,xup⟩ := td_zip_exists_l Z pair fx fu
    obtain_dep ⟨q,fq,xvq⟩ := td_zip_exists_l Z pair' fx fv
    obtain_dep ⟨bp,bq⟩ := (reflect fw fu fv fp fq xsw uvs xup xvq).mp bw
    exact ⟨(tp_zip_branch_l Z pair fx).mpr ⟨u,p,fu,fp,xup,bp⟩,
      (tp_zip_branch_l Z pair' fx).mpr ⟨v,q,fv,fq,xvq,bq⟩⟩
  · rintro ⟨hp,hq⟩
    have fx := fn0_of_function_l K (hp.elim fun _ h => h.2.2.1)
    obtain_dep ⟨u,p,fu,fp,xup,bp⟩ := (tp_zip_branch_l Z pair fx).mp hp
    obtain_dep ⟨v,q,fv,fq,xvq,bq⟩ := (tp_zip_branch_l Z pair' fx).mp hq
    obtain_dep ⟨s,fs,uvs⟩ := td_zip_exists_l Z supports fu fv
    obtain_dep ⟨w,fw,xsw⟩ := td_zip_exists_l Z prod fx fs
    exact (tp_zip_branch_l Z prod fx).mpr ⟨s,w,fs,fw,xsw,(reflect fw fu fv fp fq xsw uvs xup xvq).mpr ⟨bp,bq⟩⟩



variable {w R κ:M.Domain} (real:Baire_d J w R) (card:M.IsInfiniteCardinal J w κ)
variable {h k:M.Domain→Prop}

include real card in
theorem zpc_and (a:ZhuSuslinPC Z w R κ h) (b:ZhuSuslinPC Z w R κ k):
    ZhuSuslinPC Z w R κ (fun x=>h x∧k x):=by
  obtain ⟨A,ar,⟨Y,F,T,yp,fs,tt,pr⟩,pa⟩:=a
  obtain ⟨B,_br,⟨C,G,S,cp,gs,st,qr⟩,pb⟩:=b
  obtainₛ D,ds:=⟪κ × κ⟫ using J
  obtainₛ L,prod:=⟪w × D⟫ using J
  obtain ⟨H,space⟩:=ZF.fseq_space_exists_l J Z real.1 L
  obtain ⟨f,ff,readf⟩:=tp_fork_map_l Z ds prod yp
  obtain ⟨g,gf,readg⟩:=tp_fork_right_map_l Z ds prod cp
  obtain ⟨U,pu⟩:=tr_pull_exists_l J Z f H T
  obtain ⟨V,pv⟩:=tr_pull_exists_l J Z g H S
  obtain ⟨W,iv⟩:=tree_inter_exists_l Z U V
  have read q n s i j p t (qL:M.mem q L) (qn:KPair_d M q n s) (sij:KPair_d M s i j)
      (pn:KPair_d M p n i) (tn:KPair_d M t n j):
      Rd_entry_d q p f∧Rd_entry_d q t g:=by
    obtain ⟨n',nw,s',sd,qn'⟩:=(prod q).mp qL
    obtain ⟨rfl,rfl⟩:=J.injective qn qn'
    obtain ⟨i',ik,j',jk,sij'⟩:=(ds s).mp sd
    obtain ⟨rfl,rfl⟩:=J.injective sij sij'
    exact ⟨(readf q p).mpr ⟨qL,n,i,s,j,qn,sij,pn,(yp p).mpr ⟨n,nw,i,ik,pn⟩⟩,
      (readg q t).mpr ⟨qL,n,i,s,j,qn,sij,tn,(cp t).mpr ⟨n,nw,j,jk,tn⟩⟩⟩
  have wt:Tree_d H W:=tree_inter_l (pu.tree_l J Z ff space fs tt) (pv.tree_l J Z gf space gs st) iv
  have law x:=tp_inter_read_l Z real.1 yp cp ds prod space fs gs ff gf read pu pv iv (x:=x)
  obtain ⟨id,ii,_⟩:=ZF.exists_identityBijection Z J κ
  obtain ⟨j,ji⟩:=ZF.infinite_product_l J Z real.1 card ⟨id,ii⟩ ⟨id,ii⟩ ds
  obtain ⟨e,ei⟩:=exists_coord_inj Z prod yp ji
  obtain ⟨V,vt,_,vr⟩:=recode_tree_of_inj Z real.1 ei space fs wt
  obtainₛ X,xr:=⟪x∈A | x∈B⟫
  exact ⟨X,fun x xx=>ar x ((xr x).mp xx).1,⟨Y,F,V,yp,fs,vt,fun x xf=>
    (vr x).trans ((law x).trans ((and_congr (pr x xf) (qr x xf)).trans (xr x).symm))⟩,
    fun x xf=>(xr x).trans (and_congr (pa x xf) (pb x xf))⟩

include real in
theorem zpc_or (a:ZhuSuslinPC Z w R κ h) (b:ZhuSuslinPC Z w R κ k):
    ZhuSuslinPC Z w R κ (fun x=>h x∨k x):=by
  obtain ⟨A,ar,⟨Y,F,T,yp,fs,tt,pr⟩,pa⟩:=a
  obtain ⟨B,br,⟨C,G,S,cp,gs,st,qr⟩,pb⟩:=b
  have eq:C=Y:=Z.1.eq_of_same_members _ _ fun q=>(cp q).trans (yp q).symm
  subst C
  have eq:G=F:=Z.1.eq_of_same_members _ _ fun q=>(gs q).trans (fs q).symm
  subst G
  obtainₛ U,ur:=⟪T ∪ S⟫
  have ut:Tree_d F U:=⟨fun p pu=>((ur p).mp pu).elim (tt.1 p) (st.1 p),
    fun p pu r rf rp=>(ur r).mpr (((ur p).mp pu).elim (fun t=>.inl (tt.2 p t r rf rp)) (fun s=>.inr (st.2 p s r rf rp)))⟩
  have proj x (xf:Fn0_d w w x):
      Tp_projection_d J w w Y F U x↔Tp_projection_d J w w Y F T x∨Tp_projection_d J w w Y F S x:=by
    constructor
    · rintro ⟨q,qf,branch,px⟩
      have all:∀p,M.mem p F→M.MemberSubset p q→M.mem p U:=branch
      by_cases bt:∀p,M.mem p F→M.MemberSubset p q→M.mem p T
      · exact .inl ⟨q,qf,bt,px⟩
      · obtain ⟨p,hp⟩:=Classical.not_forall.mp bt
        have pf:M.mem p F:=Classical.byContradiction fun no=>hp (fun hit=> (no hit).elim)
        have pq:M.MemberSubset p q:=Classical.byContradiction fun no=>hp (fun _ hit=>(no hit).elim)
        have npt:¬M.mem p T:=fun hit=>hp (fun _ _=>hit)
        refine .inr ⟨q,qf,?_,px⟩
        intro s sf sq
        obtain ⟨i,iw,pi⟩:=(fs p).mp pf
        obtain ⟨j,jw,sj⟩:=(fs s).mp sf
        obtain ⟨n,nw,il,jl⟩:=gh_max_nat Z (real.1.isOrdinal K) iw jw
        obtain ⟨v,vf,vc,_⟩:=ds_prefix_l J Z real.1 qf nw
        have vq: M.MemberSubset v q:=(ds_restrict_iff_l J vf qf.1).mp vc
        have pv:M.MemberSubset p v:=by
          intro d dp
          obtain ⟨u,ui,t,_,pair⟩:=(fn0_of_function_l K pi).1 _ dp
          have uq:Rd_entry_d u t q:=⟨d,pair,pq d dp⟩
          obtain ⟨d',e,de⟩:=(vc.2 u t).mpr ⟨il u ui,uq⟩
          exact J.unique e pair ▸ de
        have sv:M.MemberSubset s v:=by
          intro d dp
          obtain ⟨u,ui,t,_,pair⟩:=(fn0_of_function_l K sj).1 _ dp
          have uq:Rd_entry_d u t q:=⟨d,pair,sq d dp⟩
          obtain ⟨d',e,de⟩:=(vc.2 u t).mpr ⟨jl u ui,uq⟩
          exact J.unique e pair ▸ de
        have vv: M.mem v F:=(fs v).mpr ⟨n,nw,vf⟩
        rcases (ur v).mp (all v vv vq) with vt|vs
        · exact (npt (tt.2 v vt p pf pv)).elim
        · exact st.2 v vs s sf sv
    · rintro (⟨q,qf,t,px⟩|⟨q,qf,s,px⟩)
      · exact ⟨q,qf,fun p pf pq=>(ur p).mpr (.inl (t p pf pq)),px⟩
      · exact ⟨q,qf,fun p pf pq=>(ur p).mpr (.inr (s p pf pq)),px⟩
  obtainₛ X,xr:=⟪A ∪ B⟫
  exact ⟨X,fun x xx=>((xr x).mp xx).elim (ar x) (br x),⟨Y,F,U,yp,fs,ut,fun x xf=>
    (proj x xf).trans ((or_congr (pr x xf) (qr x xf)).trans (xr x).symm)⟩,
    fun x xf=>(xr x).trans (or_congr (pa x xf) (pb x xf))⟩

#print axioms zpc_and
#print axioms zpc_or
end UltimateL.RouteCol
