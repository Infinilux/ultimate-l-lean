import UBPointedOutputTree
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 3000000

set_predicate VpPointedPerfect / vpPointedPerfect_m (R S F B T) in M using Z.1,K :=
  ⟪VpPerfectTree(R,F,T) ∧ ∀ y ∈ R,branch_sat_l(F,T,y) → y ∈ B ∧ RelLe(S,T,y)⟫

theorem vp_frame_tree_inhabited {w R F L H σ z P U : M.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w w F) (clock : Turns Z w L H)
    (np : Npair_d J w P) (zf : M.IsSetFunctionFromTo J z w w)
    (σf : M.IsSetFunctionFromTo J σ F w)
    (law : ∀ a,M.mem a U ↔ M.mem a F ∧ VpPointedNode Z w R L H σ z P a) :
    ∃ a,M.mem a U := by
  obtain ⟨x,xf,xz,_⟩ := clock.join zf zf
  obtain ⟨t,tf,tx,_⟩ := clock.join xf xf
  obtain ⟨r,rf,follow,opp⟩ := battle Z false clock.hw space σf tf
  have rx : Re_d J L r x := by
    refine restrict_by (Z:=Z) clock.left.1 rf xf ?_
    intro i j q ij iq
    obtain ⟨k,ik,kq⟩ := (tx.2 i q).mp iq
    obtain rfl := clock.left.1.1.2 i j k ij ik
    exact opp j (clock.left.1.output_mem_of_pairMember ij) (clock.even i j ij) q kq
  obtain ⟨y,yf,ry⟩ := re_exists_l J Z clock.right.1 rf
  obtain ⟨v,vf,rv⟩ := rp_exists_l J Z np yf xf
  obtain ⟨o,_,ow⟩ := clock.hw.1.1
  obtain ⟨a,af,ac,_⟩ := ds_prefix_l J Z clock.hw vf ow
  exact ⟨a,(law a).mpr ⟨(space a).mpr ⟨o,ow,af⟩,r,x,y,v,
    ⟨(real.2 r).mpr rf,(real.2 x).mpr xf,(real.2 y).mpr yf,follow,rx,ry,xz⟩,
    rv,(ds_restrict_iff_l J af vf.1).mp ac⟩⟩

/-- Actual relative pointed-perfect-tree density (Larson 9.4.2).
Every positive set has an actual nonempty perfect tree, all of whose
ambient branches lie in the set and construct the tree relative to S.
The proof makes the tree in L(S,c) for a single true response code.
No degree-representative selector or external wellfoundedness. -/
theorem vp_actual_pointed_perfect_tree {w R S B F : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (sord : ∀ q,M.mem q S → M.IsOrdinal q)
    (space : Fseq_space_d J w w F)
    (positive : RelPositive R S B) :
    ∃ T,VpPointedPerfect (M:=M) R S F B T := by
  obtain ⟨idx,num⟩ := gs_number_exists_l J Z real.1 space
  obtain ⟨L,H,clock,uniform⟩ := relative_clock Z (S:=S) real.1
  obtain ⟨c,σ,cr,dec,win⟩ := positive_response_game Z real ad space num clock uniform positive
  obtain ⟨A,seed⟩ := seed_exists Z S c
  let W := la_model_zf_l A Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP W)
  let N := relativeModel Z A
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let c0 : N.Domain := ⟨c,seed.contains_right Z⟩
  obtain ⟨w0,L0,H0,ew,eL,eH,clock0⟩ := uniform c A seed
  have ew' : e.map w0=w := ew
  have rbig : Baire_d J (e.map w0) R := ew'.symm ▸ real
  have cbig : M.IsSetFunctionFromTo J (e.map c0) (e.map w0) (e.map w0) :=
    ew'.symm ▸ (real.2 c).mp cr
  have c0f := function_down Z W e cbig
  obtain ⟨σ0,es⟩ := strategy_from_real Z W e clock0.hw ew space num c0f dec
  obtain ⟨F0,space0⟩ := ZF.fseq_space_exists_l I W clock0.hw w0
  have eF : e.map F0=F := Z.1.eq_of_same_members _ _ fun s=>
    (finite_natural_space_image Z W e clock0.hw space0 s).trans (ew.symm ▸ space s).symm
  have σbig : M.IsSetFunctionFromTo J (e.map σ0) (e.map F0) (e.map w0) :=
    es.symm ▸ eF.symm ▸ ew'.symm ▸ dec.1
  have σ0f := function_down Z W e σbig
  obtain ⟨R0,real0⟩ := baire_exists_l I W clock0.hw
  obtain ⟨P0,np0⟩ := npair_exists_l I W clock0.hw
  obtain ⟨U0,tree0,law0⟩ := vp_pointed_frame_tree W (R:=R0) (L:=L0) (H:=H0) (σ:=σ0) (z:=c0) (N:=P0) space0
  have np := vp_npair_image Z W e np0
  have npb : Npair_d J w (e.map P0) := ew ▸ np
  obtain ⟨U,tree,law⟩ := vp_pointed_frame_tree Z (R:=R) (L:=L) (H:=H) (σ:=σ) (z:=c) (N:=e.map P0) space
  have bigLaw : ∀ a,M.mem a U ↔ M.mem a (e.map F0) ∧
      VpPointedNode Z (e.map w0) R (e.map L0) (e.map H0) (e.map σ0) (e.map c0) (e.map P0) a := by
    rw [eF,show e.map w0=w from ew,show e.map L0=L from eL,show e.map H0=H from eH,es]
    exact law
  have eU := vp_pointed_frame_tree_image Z W e rbig real0 clock0 space0 σ0f ((real0.2 c0).mpr c0f) np0 law0 bigLaw
  have σf := dec.1
  have split := vp_pointed_frame_split Z real ad sord space clock npb uniform σf win law
  have localsplit := vp_splitting_down Z W e np0 space0 tree0.1
    (show ∀ a,M.mem a (e.map U0) → Sp_d J (e.map w0) (e.map P0) (e.map U0) a by
      rw [eU,show e.map w0=w from ew]
      exact split)
  obtain ⟨a,au⟩ := vp_frame_tree_inhabited W real0 space0 clock0 np0 c0f σ0f law0
  obtain ⟨Id,idb⟩ := ZF.exists_identityBijection W I w0
  have count := ZF.countable_fseq_l I W clock0.hw ⟨Id,idb.1⟩ space0
  obtain ⟨SL,SH,sp⟩ := splitting_l I W clock0.hw count tree0.1 localsplit
  obtain ⟨T,perfect,paths⟩ := vp_output_tree Z W e rbig real0 space0 np0 sp au
  refine ⟨e.map T,⟨eF ▸ perfect,?_⟩⟩
  intro y yr path
  have pw := paths y yr (eF.symm ▸ path)
  have bigsp := vp_split_image Z W e np0 sp
  have btree : Tree_d (e.map F0) (e.map U0) := eF.symm ▸ eU.symm ▸ tree
  obtain ⟨x,t,xr,tr,rp,branch⟩ := pw_realize_l J Z rbig
    (finite_natural_space_image Z W e clock0.hw space0) np bigsp (e.mem.mpr au) btree (fun _ h=>h) yr pw
  have br : Branch_d F U t := eF ▸ eU ▸ branch
  obtain ⟨r,x',y',frame,qt⟩ := vp_pointed_frame_branch Z real clock npb space
    (fun a au=> (law a).mp au) tr br cr
  obtain ⟨rr,xr',yr',follow,rx,ry,xz⟩ := frame
  obtain ⟨u,ur,v,vr,vB,ru,rv,uv⟩ := win r rr follow
  have eqv : v=y' := re_unique_l J Z.1 rv ry
  have equ : u=x' := re_unique_l J Z.1 ru rx
  have aa := (rp_subset_l J npb ((real.2 y).mp yr) ((real.2 x).mp xr) rp qt).mp (fun _ h=>h)
  have bb := (rp_subset_l J npb ((real.2 y').mp yr') ((real.2 x').mp xr') qt rp).mp (fun _ h=>h)
  have ey : y'=y := Z.1.eq_of_same_members _ _ fun p=>⟨bb.1 p,aa.1 p⟩
  have ex : x'=x := Z.1.eq_of_same_members _ _ fun p=>⟨bb.2 p,aa.2 p⟩
  subst u
  subst v
  subst x'
  subst y'
  have cy : RelLe S c y := rel_le_trans Z
    (clock_reindex_relative Z ((real.2 x).mp xr) clock uniform false xz) uv
  have Tc : RelLe S (e.map T) c := (rel_le_seed Z seed).mpr T.property
  exact ⟨vB,rel_le_trans Z Tc cy⟩

#print axioms vp_actual_pointed_perfect_tree
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
