import FakeSupPrefixIndex
import UltimateL_WoodinCoordinateScaleClosure
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 8000000

/-- A native two-real membership limit law for the child payoff. The
norm table is total only over the good universal inputs X and all
universal reals; the limiting first input need not already belong X. -/
def UniversalChildLimit (w R X Y Λ G : M.Domain) (good:M.Domain→M.Domain→Prop) : Prop :=
  ∀ x y A H V,M.mem x R→M.mem y R→
    M.IsSetFunctionFromTo J A w X→M.IsSetFunctionFromTo J H w R→M.IsSetFunctionFromTo J V w Y→
    (∀ i r,Rd_entry_d i r A→Initial i x r)→
    (∀ i r,Rd_entry_d i r H→Initial i y r)→
    (∀ i u r v,Rd_entry_d i u A→Rd_entry_d i r H→Rd_entry_d i v V→ChildNorm G u r v)→
    (∀ n,M.mem n w→EventualLexPrefix w Λ Y V n)→good x y

set_predicate PrefixRowIndex / prefixRowIndex_m (w T E F y n h) in M using Z.1,J :=
  ⟪∃ s∈T,∃ i∈w,rd_entry0_sat_l(i,s,E) ∧ rd_entry0_sat_l(i,h,F) ∧ Formula.satisfies_isRestriction_iff(s,y,n)⟫

/-- The membership-only scale property is closed under one universal
real quantifier, with actual ordinal-labelled norm graph. All comparison
games, selection, finite word indices and reindexing above are constructed
inside the original model. This is one propagation step, not the
infinite closed-real-game representation theorem. -/
theorem universal_semiscale_step
    {w R Λ X Y P G : M.Domain} (good:M.Domain→M.Domain→Prop)
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (oΛ:M.IsOrdinal Λ)
    (_sub:M.MemberSubset X R) (domain:∀ x,M.mem x R→(M.mem x X↔∀ y,M.mem y R→good x y))
    (prod:M.IsCartesianProduct J P X R) (gf:M.IsSetFunctionFromTo J G P Y)
    (words:∀ v,M.mem v Y→Fn0_d w Λ v)
    (childLimit:UniversalChildLimit Z w R X Y Λ G good) :
    ∃ γ U C,M.IsOrdinal γ∧M.IsFunctionSpace J U w γ∧M.IsSetFunctionFromTo J C X U∧
      ScaleCoordinateLimit w γ X C := by
  obtain ⟨T,E,ts,ef,eonto⟩ := finite_prefix_enum Z real
  obtain ⟨γ,B,F,oγ,bs,ff,rank⟩ := uniform_prefix_ranks Z real ad dc oΛ prod gf words ts ef
  obtain ⟨C,U,us,cf,vec⟩ := rank_vectors Z bs ff
  refine ⟨γ,U,C,oγ,us,cf,fun x a fx fa event=>?_⟩
  have xr := (real.2 x).mpr (fn0_function_l K fx)
  obtain ⟨v,A,vf,af,diag⟩ := scale_reindex_by_least_cutoffs Z real.1
    (fun r h g rh rg=>cf.1.2 r h g rh rg)
    (fun r h rh=>fn0_of_function_l K ((us h).mp (cf.output_mem_of_pairMember rh)))
    (fun r rx=> (cf.2.2 r rx).elim fun h hh=>⟨h,hh.2⟩) fx fa event
  apply (domain x xr).mpr
  intro y yr
  obtainₛ W,wr := ⟪w ∪ B⟫
  obtainₛ S,_rel,sr := ⟪n, h∈W | h∈B ∧ PrefixRowIndex(w,T,E,F,y,n,h)⟫ using J
  have total (n:M.Domain) (nw:M.mem n w) : ∃ h,M.mem h B∧Rd_entry_d n h S := by
    obtain ⟨s,sf,res,_⟩ := ds_prefix_l J Z real.1 ((real.2 y).mp yr) nw
    have st := (ts s).mpr ⟨n,nw,sf⟩
    obtain ⟨i,iw,is⟩ := eonto s st
    obtain ⟨h,hB,ih⟩ := ff.2.2 i iw
    exact ⟨h,hB,(sr n h).mpr ⟨(wr n).mpr (.inl nw),(wr h).mpr (.inr hB),hB,s,st,i,iw,is,ih,res⟩⟩
  obtain ⟨D,df0,dr⟩ := dc_uniformize_l Z real.1 dc total
  have df := fn0_function_l K df0
  have dRead n h (nh:Rd_entry_d n h D) : PrefixRowIndex Z w T E F y n h :=
    ((sr n h).mp (dr n h nh)).2.2.2
  -- Each selected prefix rank is a coordinate of the original uniform
  -- norm vector. The reindexed diagonal therefore stabilizes that row.
  have stable n h (nh:Rd_entry_d n h D) : ∃ m,M.mem m w∧RankStableCutoff w X A h m := by
    obtain ⟨s,st,i,iw,is,ih,res⟩ := dRead n h nh
    obtain ⟨m,im,mw⟩ := real.1.1.2 i iw
    refine ⟨m,mw,fun k kw km l lw lm u uX t tX ku lt b ub=>?_⟩
    have ik : M.mem i k := by
      rcases KP.ordinal_trichotomy_l K (real.1.members_areOrdinals K m mw) (real.1.members_areOrdinals K k kw) with eq|mk|bad
      · exact eq ▸ im.predecessor_mem
      · exact (real.1.members_areOrdinals K k kw).transitive m mk i im.predecessor_mem
      · exact (km bad).elim
    have il : M.mem i l := by
      rcases KP.ordinal_trichotomy_l K (real.1.members_areOrdinals K m mw) (real.1.members_areOrdinals K l lw) with eq|ml|bad
      · exact eq ▸ im.predecessor_mem
      · exact (real.1.members_areOrdinals K l lw).transitive m ml i im.predecessor_mem
      · exact (lm bad).elim
    obtain ⟨z,_,iz⟩ := fx.2.1 i iw
    obtain ⟨q,_,iq⟩ := vf.2.1 i iw
    obtain ⟨p,up,pre⟩ := diag k kw u ku
    obtain ⟨p',tp',pre'⟩ := diag l lw t lt
    have hB := ff.output_mem_of_pairMember ih
    have uq := (vec u p up i iw h hB ih q).mp (pre i ik z q iz iq).2
    have tq := (vec t p' tp' i iw h hB ih q).mp (pre' i il z q iz iq).2
    exact (((bs h).mp hB).1.2 u q b uq ub) ▸ tq
  have cmp n h x x' b (nh:Rd_entry_d n h D) (xb:Rd_entry_d x b h) (x'b:Rd_entry_d x' b h) :
      ∃ f,RestrictedTransport Z w R Y Λ y G n x x' f := by
    obtain ⟨s,st,i,iw,is,ih,res⟩ := dRead n h nh
    exact prefix_table_transport Z real yr (df.input_mem_of_pairMember nh) res (rank i s h is ih) x x' b xb x'b
  obtain ⟨L,A',H,V,lf,af',hf,vf',above,index,near,rread,ev⟩ :=
    universal_limit_reindex Z real dc yr oΛ (fn0_function_l K af) words prod gf df
      (fun h hB=>(bs h).mp hB) stable cmp
  refine childLimit x y A' H V xr yr af' hf vf' ?_ near rread ev
  intro i r ir
  have iw := af'.input_mem_of_pairMember ir
  obtain ⟨k,kw,ik⟩ := lf.2.2 i iw
  obtain ⟨r',r'X,kr'⟩ := af.2.1 k kw
  obtain rfl := af'.1.2 i r r' ir (index i k r' ik kr')
  obtain ⟨g,rg,read⟩ := diag k kw r kr'
  intro j ji z jz
  have jk := (real.1.members_areOrdinals K k kw).transitive i (above i k ik) j ji
  obtain ⟨b,_,jb⟩ := vf.2.1 j ((real.1.isOrdinal K).transitive i iw j ji)
  exact (read j jk z b jz jb).1

#print axioms universal_semiscale_step
end UltimateL.RouteUniform
