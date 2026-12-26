import ColumnReadyResponseUnique
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2000000

set_predicate VpPackedRaw / vp_packed_raw_m (R A E w L H idx z p x v) in M using I,Z.1 :=
  ⟪∃n∈w,∃c∈R,∃a∈R,re_sat_l(L,p,a)∧rd_entry0_sat_l(z,n,a)∧re_sat_l(H,p,c)∧
    ∃σ,re_sat_l(idx,c,σ)∧∃r∈R,Gm_follows_d[false] (w,σ,r)∧re_sat_l(L,r,x)∧
    ∃y∈R,re_sat_l(H,r,y)∧rd_entry0_sat_l(x,y,A)∧rd_entry0_sat_l(y,x,A)∧
    ∃e,rd_entry0_sat_l(y,e,E)∧rd_entry0_sat_l(n,v,e)⟫

theorem vp_packed_raw_unique {w R A E L H T idx z p x v v' : M.Domain}
    (real : Baire_d I w R) (clock : Turns Z w L H) (num : Gs_number_d I w T idx)
    (xr : M.mem x R) (enum : M.IsSetFunction I E)
    (ef : ∀y e,Rd_entry_d y e E → M.IsSetFunction I e)
    (a : VpPackedRaw Z R A E w L H idx z p x v)
    (b : VpPackedRaw Z R A E w L H idx z p x v') : v=v' := by
  obtain ⟨n,nw,c,cr,a,ar,la,zn,hc,s,rs,r,rr,fol,lx,y,yr,hy,xy,yx,e,ye,ev⟩ := a
  obtain ⟨n',nw',c',cr',a',ar',la',zn',hc',s',rs',r',rr',fol',lx',y',yr',hy',xy',yx',e',ye',ev'⟩ := b
  have aq := re_unique_l I Z.1 la' la
  subst a'
  have cq := re_unique_l I Z.1 hc' hc
  subst c'
  have nq := ((real.2 a).mp ar).1.2 z n' n zn' zn
  subst n'
  have sq := re_unique_l I Z.1 rs' rs
  subst s'
  obtain ⟨t,tf⟩ := gs_decode_l I Z num.function.1 ((real.2 c).mp cr)
  have st := re_unique_l I Z.1 rs (gs_decode_re Z num tf)
  subst t
  have rq := vp_response_play_unique Z real clock tf.1.1 rr rr' ((real.2 x).mp xr) lx lx' fol fol'
  subst r'
  have yq := re_unique_l I Z.1 hy' hy
  subst y'
  have eq := enum.2 y e' e ye' ye
  subst e'
  exact (ef y e ye).2 n v v' ev ev'

theorem vp_packed_raw_section {w R S A E L H T idx z p g D V F : M.Domain}
    (real : Baire_d I w R) (clock : Turns Z w L H)
    (words : Fseq_space_d I w w T) (num : Gs_number_d I w T idx)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (rel : ∀x y,M.mem x R → M.mem y R → (Rd_entry_d x y A ↔ RelLe S x y))
    (sec : RelSection D F V g)
    (code : RelPackedCode Z w R S E L H idx z p g) :
    ∃c,M.mem c R ∧ ∀x,M.mem x R → RelLe S c x → ∀d,RelDegree R S x d →
      ∃v,M.mem v V ∧ Rd_entry_d d v g ∧ VpPackedRaw Z R A E w L H idx z p x v := by
  obtain ⟨n,nw,c,cr,a,ar,la,zn,hc,s,rs,win⟩ := code
  obtain ⟨t,tf⟩ := gs_decode_l I Z num.function.1 ((real.2 c).mp cr)
  have sq := re_unique_l I Z.1 rs (gs_decode_re Z num tf)
  subst t
  refine ⟨c,cr,?_⟩
  intro x xr cx d dx
  obtain ⟨r,rr,rx,follow,lx⟩ := relative_play_split Z real words num cr xr tf cx clock uniform false
  obtain ⟨x',xr',y,yr,lx',hy,xy,d',v,e,dy,dv,ye,nv⟩ := win r rr follow
  have eqx := re_unique_l I Z.1 lx' lx
  subst x'
  have yx := rel_le_trans Z (clock_reindex_relative Z ((real.2 r).mp rr) clock uniform true hy) rx
  have eqd := (relative_degree_eq Z yr xr dy dx).mpr ⟨yx,xy⟩
  subst d'
  have vf := (fn0_function_l K sec.1).output_mem_of_pairMember dv
  exact ⟨v,vf,dv,n,nw,c,cr,a,ar,la,zn,hc,s,rs,r,rr,follow,lx,y,yr,hy,
    (rel x y xr yr).mpr xy,(rel y x yr xr).mpr yx,e,ye,nv⟩

#print axioms vp_packed_raw_unique
#print axioms vp_packed_raw_section
end UltimateL.RouteCol
