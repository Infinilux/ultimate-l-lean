import UltimateL_WoodinGHNativePresentedCarrier
import UltimateL_WoodinGHVoteRootCoherence

/-! Only the predecessor-closed column of the low carrier needs
congruence. The surrounding voted graph may remain a weak collapse
and need not be ready or agree with full membership. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- A true name of the original low set T has a presented incoming
column. Pred-closure and congruence are asked only there; no separate
name of a satisfaction code is needed. -/
def GhWeakRootColumn (w R f g Y T : M.Domain) : Prop :=
  ∃ P W F t, Wc_map_d R P W F ∧ Rd_entry_d t T F ∧
    (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ d, GhCodePair w f g a b d ∧ M.mem d Y) ∧
    (∀ a b, Rd_entry_d b t P → Rd_entry_d a b P → Rd_entry_d a t P) ∧
    (∀ a b d, Rd_entry_d a t P → Rd_entry_d b t P → Rd_entry_d d t P →
      (∀ z, Rd_entry_d z t P → (Rd_entry_d z a P ↔ Rd_entry_d z b P)) →
      Rd_entry_d a d P → Rd_entry_d b d P) ∧
    ∀ x a, M.mem x R → GhCodePair w f g x f a →
      Rd_entry_d a x F ∧ Rd_entry_d a t P

set_option maxHeartbeats 2600000 in
theorem gh_native_carrier_of_presented_weak_root_column {w R θ f g Y T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g)
    (trT : M.TransitiveSet T) (pres : GhPresented Z w R θ Y) (frame : GhWeakRootColumn (M := M) w R f g Y T) :
    GhNativeCarrier Z w R θ f g T := by
  obtain ⟨P,W,F,t,wf,tf,rd,closed,cg,anchors⟩ := frame
  have tw := (wf.function.bound_l tf).2
  have tr := wf.transitive T tw
  have tt := (wf.function.bound_l tf).1
  obtainₛ L,ld := ⟪a ∈ R | rd_entry0_sat_l(a,t,P)⟫
  have lr : M.MemberSubset L R := fun a al => ((ld a).mp al).1
  have la a (at' : Rd_entry_d a t P) : M.mem a L :=
    (ld a).mpr ⟨((rd a t).mp at').1,at'⟩
  have belongs a x (al : M.mem a L) (ax : Rd_entry_d a x F) : M.mem x T :=
    (wf.equation t tt T tw tf x (wf.function.bound_l ax).2).mpr
      ⟨a,lr a al,((ld a).mp al).2,ax⟩
  have ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) :=
    @gh_presented_edges_pc _ Z w R θ f g Y real ad dc th _ pres rd
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have lp : GhPointclass Z w R θ (fun a => M.mem a L) := by
    apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body := fun a b => b=t ∧ Rd_entry_d a b P)
      (gh_pc_and Z real ad dc th (gh_pc_const Z real ad dc th top co.2.1 t) (ep co.1 co.2.1)))
    intro a af
    exact ⟨fun ⟨b,_,bt,ab⟩ => la a (bt ▸ ab),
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
    obtain ⟨a,ar,at',ax⟩ := (wf.equation t tt T tw tf x (tr x xt)).mp xt
    exact ⟨a,la a at',(hr a x).mpr ⟨la a at',ax⟩⟩
  obtainₛ Q,_rel,qr := ⟪a,b ∈ L | rd_entry0_sat_l(a,b,P)⟫ using J
  have wq : Wc_map_d L Q T H := by
    refine ⟨trT,fn0_of_function_l K hf,onto,?_⟩
    intro b bl y yt by' x xt
    have outer := wf.equation b (lr b bl) y (tr y yt) ((hr b y).mp by').2 x (tr x xt)
    constructor
    · intro xy
      obtain ⟨a,ar,ab,ax⟩ := outer.mp xy
      have al := la a (closed a b ((ld b).mp bl).2 ab)
      exact ⟨a,al,(qr a b).mpr ⟨al,bl,ab⟩,(hr a x).mpr ⟨al,ax⟩⟩
    · rintro ⟨a,al,ab,ax⟩
      exact outer.mpr ⟨a,lr a al,((qr a b).mp ab).2.2,((hr a x).mp ax).2⟩
  have localCg a b (al : M.mem a L) (bl : M.mem b L)
      (same : ∀ z, M.mem z L → (Rd_entry_d z a Q ↔ Rd_entry_d z b Q))
      d (dl : M.mem d L) (ad : Rd_entry_d a d Q) : Rd_entry_d b d Q := by
    apply (qr b d).mpr
    refine ⟨bl,dl,cg a b d ((ld a).mp al).2 ((ld b).mp bl).2 ((ld d).mp dl).2 ?_
      ((qr a d).mp ad).2.2⟩
    intro z zt
    have zl := la z zt
    exact ⟨fun za => ((qr z b).mp ((same z zl).mp ((qr z a).mpr ⟨zl,al,za⟩))).2.2,
      fun zb => ((qr z a).mp ((same z zl).mpr ((qr z b).mpr ⟨zl,bl,zb⟩))).2.2⟩
  have exactQ a b x y (ax : Rd_entry_d a x H) (by' : Rd_entry_d b y H) :
      Rd_entry_d a b Q ↔ M.mem x y := wq.member_l Z localCg ax by'
  have markt : GhLiteralAnchors (M := M) w R f g H := by
    intro x a xr pair
    obtain ⟨ax,at'⟩ := anchors x a xr pair
    exact (hr a x).mpr ⟨la a at',ax⟩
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
  exact gh_totalize_presented_core Z real ad dc th idx lr lp ne dp wq dRead exactQ markt

theorem gh_decoder_of_weak_root_column_vote {w R θ f g A S T x E P D G X U h : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (chart : GhPointwiseChart Z w R θ P D G)
    (vote : GhActualVote (M := M) w R P G E X U h)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (trT : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (root : GhNativeRootDecoder (M := M) T x decode)
    (columns : GhSliceLarge (M := M) U R G h (fun Y => GhWeakRootColumn (M := M) w R f g Y T)) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨sp,_,_,cols⟩ := chart
  obtain ⟨⟨n,nw,xs⟩,maxU,_,_,map,_⟩ := vote
  obtain ⟨d,Y,dx,sl,lc⟩ := gh_slice_witness Z maxU columns
  have yp := gh_presented_slice Z real ad dc th map (cols d (gh_words_inside Z sp nw xs d dx)) sl
  obtain ⟨B,Q,H,bp,wf,read,edge,marks⟩ :=
    gh_native_carrier_of_presented_weak_root_column Z real ad dc th idx trT yp lc
  have sub : M.MemberSubset B R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := bp
    exact fun c ce => ((law c).mp ce).1
  exact ⟨decode,decode_closed,B,gh_trace_of_native_decoder_data Z real dc idx xr sub decode decode_closed
    ⟨Q,T,H,A,S,wf,read,edge,marks,ar,seed,⟨st,ready⟩,root⟩,bp⟩

#print axioms gh_native_carrier_of_presented_weak_root_column
#print axioms gh_decoder_of_weak_root_column_vote
end UltimateL.Intro.RankMarker
