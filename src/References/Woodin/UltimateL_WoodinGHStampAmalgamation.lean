import UltimateL_WoodinGHStarJoinedCode
import UltimateL_WoodinGHRudSaturation
import UltimateL_WoodinGHFixedBinaryStages
import UltimateL_WoodinGHStarOmegaAmalgamation
import UltimateL_WoodinGHOmegaNameRoutes
/-! A single exact diagram for the entire internally iterated closure
under x ↦ {S,x}, including cross-stage memberships. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g e S T : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

include real ad dc th idx in
set_option maxHeartbeats 2000000 in
theorem gh_stamp_sequence_amalgamation {F V L U : M.Domain}
    (ff : M.IsSetFunctionFromTo J F R T)
    (lf : M.IsSetFunctionFromTo J L w V)
    (vr : ∀ H, M.mem H V → M.IsSetFunctionFromTo J H R U)
    (zero : ∀ e, (∀ a, ¬ M.mem a e) → Rd_entry_d e F L)
    (stamp : ∀ i, M.mem i w → ∀ H, Rd_entry_d i H L → GhFixedStarStamp Z w R θ f g S H)
    (lifts : ∀ j, M.mem j w → ∀ H, Rd_entry_d j H L → ∀ i, (i=j ∨ M.mem i j) →
      ∀ F, Rd_entry_d i F L → GhStageLift Z w R θ f g F H)
    (tr : M.TransitiveSet U) (ur : ∀ z, M.mem z U ↔ GhOmegaHit (M:=M) w R L z) :
    ∃ N, GhNativeAt Z w R θ f g U N ∧ GhStageLift Z w R θ f g F N := by
  obtain ⟨e,ee,ew⟩ := real.1.1.1
  have rpc (i) (iw : M.mem i w) : GhBinaryTest Z w R θ (GhOmegaRoute (M:=M) w R f g e i) :=
    @gh_omega_route_pointclass _ Z w R θ f g e real ad dc th idx i iw
  have mixed i j (iw : M.mem i w) (jw : M.mem j w) F G (ii : Rd_entry_d i F L) (jj : Rd_entry_d j G L) :
      GhBinaryTest Z w R θ (GhMixedEdge (M:=M) F G) :=
    @gh_all_mixed_stage_edges _ Z w R θ f g S F G real ad dc th V L lf stamp lifts i j iw jw ii jj
  obtain ⟨B,bp,br⟩ := gh_actual_joined_omega_edge_code Z real ad dc th lf rpc mixed
  have get a (ar : M.mem a R) : ∃ z, M.mem z U ∧ GhOmegaStampedValue (M:=M) w R f g e L a z := by
    obtain ⟨i,iw,p,pr,r⟩ := gh_omega_route_total (f:=f) (g:=g) ew ar
    obtain ⟨H,hv,ih⟩ := lf.2.2 i iw
    obtain ⟨z,_,pz⟩ := (vr H hv).2.2 p pr
    exact ⟨z,(ur z).mpr ⟨i,iw,H,ih,p,pr,pz⟩,i,iw,p,pr,r,H,ih,pz⟩
  obtainₛ (point) N,nf,nread := ⟪a ∈ R ↦ z ∈ U | GhOmegaStampedValue(w,R,f,g,e,L,a,z)⟫ using J
  case bound =>
    rintro a z _ ⟨i,iw,p,pr,_,H,ih,pz⟩; exact (ur z).mpr ⟨i,iw,H,ih,p,pr,pz⟩
  case unique =>
    rintro a _ z y at' ⟨j,jw,q,qr,aq,G,jg,qy⟩
    obtain ⟨i,iw,p,pr,ap,H,ih,pz⟩ := at'
    obtain ⟨rfl,rfl⟩ := gh_omega_route_unique Z real idx pr qr ap aq
    obtain rfl := lf.1.2 i H G ih jg
    exact (vr H (lf.output_mem_of_pairMember ih)).1.2 p z y pz qy
  have no : M.IsSetSurjectiveOnto J N R U := by
    intro z uz
    obtain ⟨i,iw,H,ih,p,pr,pz⟩ := (ur z).mp uz
    obtain ⟨a,ar,ap⟩ := gh_omega_route_onto (e:=e) Z real idx iw pr
    exact ⟨a,ar,(nread a z).mpr ⟨ar,i,iw,p,pr,ap,H,ih,pz⟩⟩
  have mark x a (xr : M.mem x R) (xa : GhCodePair w f g x f a) : Rd_entry_d a x N := by
    obtain ⟨_,_,_,_,_,_,_,_,anc⟩ := stamp e ew F (zero e ee)
    have ar := (real.2 a).mpr (fn0_function_l K xa.1)
    exact (nread a x).mpr ⟨ar,e,ew,a,ar,gh_omega_route_literal Z real idx xr xa,F,zero e ee,anc x xr a xa⟩
  obtain ⟨E,Q,_,_,rd,actual,wc⟩ := gh_forward_code Z real idx tr nf no
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have bridge {a b c z y} (cc : GhCodePair w f g a b c) (az : Rd_entry_d a z N) (by' : Rd_entry_d b y N) :
      M.mem c B ↔ M.mem z y := by
    obtain ⟨ar,i,iw,p,pr,ap,Fi,ii,pz⟩ := (nread a z).mp az
    obtain ⟨br',j,jw,q,qr,bq,Fj,jj,qy⟩ := (nread b y).mp by'
    constructor
    · intro cb
      obtain ⟨_,i',iw',j',jw',a',ar',b',br'',cc',p',pr',q',qr',ap',bq',G,H,ig,jh,x',y',px',qy',xy⟩ := (br c).mp cb
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br') (rf a' ar') (rf b' br'') cc cc'
      obtain ⟨rfl,rfl⟩ := gh_omega_route_unique Z real idx pr pr' ap ap'
      obtain ⟨rfl,rfl⟩ := gh_omega_route_unique Z real idx qr qr' bq bq'
      obtain rfl := lf.1.2 i Fi G ii ig
      obtain rfl := lf.1.2 j Fj H jj jh
      obtain rfl := (vr Fi (lf.output_mem_of_pairMember ii)).1.2 p z x' pz px'
      obtain rfl := (vr Fj (lf.output_mem_of_pairMember jj)).1.2 q y y' qy qy'
      exact xy
    · intro zy
      exact (br c).mpr ⟨(real.2 c).mpr (fn0_function_l K cc.1),i,iw,j,jw,a,ar,b,br',cc,p,pr,q,qr,ap,bq,Fi,Fj,ii,jj,z,y,pz,qy,zy⟩
  have lift : GhStageLift Z w R θ f g F N := by
    apply gh_stage_lift_from_test Z real ad dc th idx (test := fun p a => GhOmegaRoute (M:=M) w R f g e e a p)
    · intro A B na nb; exact rpc e ew nb na
    · exact fun p pr => gh_omega_route_onto Z real idx ew pr
    · intro p a pr ar ap x
      obtain ⟨y,_,py⟩ := ff.2.2 p pr
      have ay := (nread a y).mpr ⟨ar,e,ew,p,pr,ap,F,zero e ee,py⟩
      exact ⟨fun px => ff.1.2 p y x py px ▸ ay,fun ax => nf.1.2 a y x ay ax ▸ py⟩
  refine ⟨N,⟨B,Q,bp,wc,?_,actual,fun x xr a xa => mark x a xr xa⟩,lift⟩
  intro a b
  constructor
  · intro ab
    obtain ⟨ar,br',c,cc,_⟩ := (rd a b).mp ab
    obtain ⟨z,_,az⟩ := nf.2.2 a ar
    obtain ⟨y,_,by'⟩ := nf.2.2 b br'
    exact ⟨ar,br',c,(bridge cc az by').mpr ((actual a b z y az by').mp ab),cc⟩
  · rintro ⟨ar,br',c,cb,cc⟩
    obtain ⟨z,_,az⟩ := nf.2.2 a ar
    obtain ⟨y,_,by'⟩ := nf.2.2 b br'
    exact (actual a b z y az by').mpr ((bridge cc az by').mp cb)
include real ad dc th idx in
theorem gh_fixed_rud_closure_lift {F : M.Domain} (root : GhNativeAt Z w R θ f g T F) :
    ∃ U N, Rd_closure_d T U ∧ GhNativeAt Z w R θ f g U N ∧ GhStageLift Z w R θ f g F N := by
  obtain ⟨_,_,_,wc,_⟩ := gh_nativeAt_parts Z root
  obtain ⟨s,st,_⟩ := wc.function.2.1 f ((real.2 f).mpr (fn0_function_l K idx.fst))
  obtain ⟨U,cl⟩ := rd_closure_exists_l (ZF.models_kpi_l Z) T
  obtain ⟨V,L,lf,vr,zero,stamp,step⟩ := gh_rud_dc_stages Z real ad dc th idx root st cl
  have lifts := gh_rud_stage_lifts Z real ad dc th idx lf step
  obtain ⟨tr,ur⟩ := gh_rud_saturation_range Z real cl wc.onto lf vr zero stamp lifts step
  obtain ⟨N,chart,lift⟩ := gh_stamp_sequence_amalgamation Z real ad dc th idx (fn0_function_l K wc.function) lf vr zero stamp lifts tr ur
  exact ⟨U,N,cl,chart,lift⟩
#print axioms gh_stamp_sequence_amalgamation
#print axioms gh_fixed_rud_closure_lift
end UltimateL.Intro.RankMarker
