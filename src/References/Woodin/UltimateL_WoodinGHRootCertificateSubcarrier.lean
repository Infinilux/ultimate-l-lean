import UltimateL_WoodinGHLeastOriginalRootLayer
import YesMetaZFC.SetTheory.CumulativeRelativeClosure

/-! A true structural code retains its full carrier. If the carrier is
one named member of a presented ambient native graph, its entire
native graph can be presented by restricting to the corresponding
column. This uses pointclass closure, not a clopen name block. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_smem_code_retains_carrier {c X P W : M.Domain}
    (sm : Smem_d J c X P) (tr : M.TransitiveSet W) (cw : M.mem c W) :
    M.mem X W := by
  have pair : KPair_d M c X P := sm.1.1
  obtain ⟨s,t,hs,_,last⟩ := pair
  exact tr s (tr c cw s ((last s).mpr (.inl rfl))) X ((hs X).mpr rfl)

theorem gh_nonpresented_real_set_blocks_satisfaction_code {w R θ f g T X A c P W α : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g)
    (tr : M.TransitiveSet T) (rank : Vr_d T α X) (xt : M.mem X T)
    (rx : M.mem R X) (at' : M.mem A T) (ar : M.MemberSubset A R)
    (miss : ¬ GhPresented Z w R θ A)
    (sm : Smem_d J c X P) (cw : M.mem c W) :
    ¬ GhNativeCarrier Z w R θ f g W := by
  intro native
  have save := native
  obtain ⟨_,_,_,_,wf,_,_,_⟩ := native
  have ax := rank.subset_mem_l tr xt rx at' ar
  have xw := gh_smem_code_retains_carrier Z sm wf.transitive cw
  exact gh_nonpresented_real_set_blocks_native_ancestor Z real ad dc th idx xw ax ar miss save

set_option maxHeartbeats 2600000 in
theorem gh_native_carrier_of_named_transitive_subcarrier {w R θ f g W T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g)
    (native : GhNativeCarrier Z w R θ f g W) (tw : M.mem T W)
    (tr : M.TransitiveSet T) (rt : M.MemberSubset R T) :
    GhNativeCarrier Z w R θ f g T := by
  obtain ⟨E,P,F,pres,wf,rd,edge,lit⟩ := native
  obtain ⟨t,tt,tv⟩ := wf.onto T tw
  obtainₛ L,ld := ⟪a ∈ R | rd_entry0_sat_l(a,t,P)⟫
  have lr : M.MemberSubset L R := fun a al => ((ld a).mp al).1
  have mem a x (ax : Rd_entry_d a x F) : M.mem a L ↔ M.mem x T :=
    (ld a).trans ((and_iff_right (wf.function.bound_l ax).1).trans (edge a t x T ax tv))
  have ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) :=
    @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres rd
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have lp : GhPointclass Z w R θ (fun a => M.mem a L) := by
    apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body := fun a b => b=t ∧ Rd_entry_d a b P)
      (gh_pc_and Z real ad dc th (gh_pc_const Z real ad dc th top co.2.1 t) (ep co.1 co.2.1)))
    intro a af
    have ar := (real.2 a).mpr (fn0_function_l K af)
    exact ⟨fun ⟨b,_,bt,ab⟩ => (ld a).mpr ⟨ar,bt ▸ ab⟩,
      fun al => ⟨t,tt,rfl,((ld a).mp al).2⟩⟩
  obtainₛ (point) H,hf,hr := ⟪a ∈ L ↦ x ∈ T | rd_entry0_sat_l(a,x,F)⟫ using J
  case total =>
    intro a al
    obtain ⟨x,_,ax⟩ := wf.function.2.1 a (lr a al)
    exact ⟨x,ax⟩
  case unique =>
    intro a _ x y ax ay
    exact (fn0_function_l K wf.function).1.2 _ _ _ ax ay
  have onto x (xt : M.mem x T) : ∃ a, M.mem a L ∧ Rd_entry_d a x H := by
    obtain ⟨a,_,ax⟩ := wf.onto x (wf.transitive T tw x xt)
    have al := (mem a x ax).mpr xt
    exact ⟨a,al,(hr a x).mpr ⟨al,ax⟩⟩
  obtainₛ Q,_rel,qr := ⟪a,b ∈ L | rd_entry0_sat_l(a,b,P)⟫ using J
  have xe a b x y (ax : Rd_entry_d a x H) (by' : Rd_entry_d b y H) :
      Rd_entry_d a b Q ↔ M.mem x y := by
    obtain ⟨al,ax'⟩ := (hr a x).mp ax
    obtain ⟨bl,by''⟩ := (hr b y).mp by'
    exact (qr a b).trans ((and_iff_right al).trans ((and_iff_right bl).trans (edge a b x y ax' by'')))
  have wq : Wc_map_d L Q T H := by
    refine ⟨tr,fn0_of_function_l K hf,onto,?_⟩
    intro b bl y yt by' x xt
    constructor
    · intro xy
      obtain ⟨a,al,ax⟩ := onto x xt
      exact ⟨a,al,(xe a b x y ax by').mpr xy,ax⟩
    · rintro ⟨a,_,ab,ax⟩
      exact (xe a b x y ax by').mp ab
  have markt : GhLiteralAnchors (M := M) w R f g H := by
    intro x a xr pair
    have ax := lit x a xr pair
    exact (hr a x).mpr ⟨(mem a x ax).mpr (rt x xr),ax⟩
  have ne : ∃ a, M.mem a L := by
    have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
    obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.fst
    exact ⟨a,(wq.function.bound_l (markt f a fr pa)).1⟩
  have qp : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b Q) := by
    intro A B na nb
    exact gh_pc_congr Z (gh_pc_and Z real ad dc th (gh_pc_subst Z real ad dc th na lp)
      (gh_pc_and Z real ad dc th (gh_pc_subst Z real ad dc th nb lp) (ep na nb)))
      (fun x _ => (qr (A x) (B x)).symm)
  obtain ⟨D,dp,df⟩ := gh_pc_paired_image Z real ad dc th co top (Q := fun a b => Rd_entry_d a b Q) @qp f g
  have dr c (cd : M.mem c D) : M.mem c R := by
    obtain ⟨_,_,_,_,_,_,spec⟩ := dp
    exact ((spec c).mp cd).1
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have dRead a b : Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c D := by
    constructor
    · intro ab
      obtain ⟨al,bl,_⟩ := (qr a b).mp ab
      obtain ⟨c,pc⟩ := gh_codePair_exists Z real.1 idx (rf a (lr a al)) (rf b (lr b bl))
      exact ⟨lr a al,lr b bl,c,pc,(df c pc.1).mpr ⟨a,lr a al,b,lr b bl,pc,ab⟩⟩
    · rintro ⟨ar,br,c,pc,cd⟩
      obtain ⟨a',ar',b',br',pc',ab⟩ := (df c (rf c (dr c cd))).mp cd
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf a' ar') (rf b' br') pc pc'
      exact ab
  exact gh_totalize_presented_core Z real ad dc th idx lr lp ne dp wq dRead xe markt

theorem gh_decoder_of_named_presented_satisfaction_carrier {w R θ f g A S T W c P x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (native : GhNativeCarrier Z w R θ f g W)
    (sm : Smem_d J c T P) (cw : M.mem c W)
    (tr : M.TransitiveSet T) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (root : GhNativeRootDecoder (M := M) T x decode) (xr : M.mem x R) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have trW : M.TransitiveSet W := by
    obtain ⟨_,_,_,_,wf,_,_,_⟩ := native
    exact wf.transitive
  have rt : M.MemberSubset R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tr R (tr S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))))
  obtain ⟨E,Q,H,pres,wf,read,edge,mark⟩ :=
    gh_native_carrier_of_named_transitive_subcarrier Z real ad dc th idx native
      (gh_smem_code_retains_carrier Z sm trW cw) tr rt
  have sub : M.MemberSubset E R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := pres
    exact fun c ce => ((law c).mp ce).1
  exact ⟨decode,decode_closed,E,gh_trace_of_native_decoder_data Z real dc idx xr sub decode decode_closed
    ⟨Q,T,H,A,S,wf,read,edge,mark,ar,seed,⟨st,ready⟩,root⟩,pres⟩

theorem gh_nonpresented_seed_blocks_full_root_certificate {w R θ f g T W A S c P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g)
    (seed : Seed (M := M) A R S) (ar : M.MemberSubset A R)
    (st : M.mem S T) (trT : M.TransitiveSet T)
    (sm : Smem_d J c T P) (cw : M.mem c W) (miss : ¬ GhPresented Z w R θ A) :
    ¬ GhNativeCarrier Z w R θ f g W := by
  intro native
  have save := native
  obtain ⟨_,_,_,_,wf,_,_,_⟩ := native
  have tw := gh_smem_code_retains_carrier Z sm wf.transitive cw
  obtain ⟨p,pr,tc⟩ := seed
  have at' := trT S st A (tc.1 p tc.2.1 A ((pr A).mpr (.inl rfl)))
  exact gh_nonpresented_real_set_blocks_native_ancestor Z real ad dc th idx tw at' ar miss save

#print axioms gh_smem_code_retains_carrier
#print axioms gh_nonpresented_real_set_blocks_satisfaction_code
#print axioms gh_native_carrier_of_named_transitive_subcarrier
#print axioms gh_decoder_of_named_presented_satisfaction_carrier
#print axioms gh_nonpresented_seed_blocks_full_root_certificate
end UltimateL.Intro.RankMarker

