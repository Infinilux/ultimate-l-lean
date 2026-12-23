import UltimateL_WoodinGHVoteRootCoherence
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
open Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- A clopen set of labels admits an internal continuous retraction.
The piecewise function is constructed in the model and fixes every
label in C. In particular, no family of choices is needed on the
complement. -/
theorem gh_clopen_name_retraction {w R C c : M.Domain}
    (real : Baire_d J w R) (sub : M.MemberSubset C R) (cc : M.mem c C)
    (localConst : ∀ x, M.mem x R → ∃ n, M.mem n w ∧
      ∀ u, M.mem u R → Initial (M := M) n x u → (M.mem x C ↔ M.mem u C)) :
    ∃ h, Map (M := M) w R h ∧ (∀ x y, Rd_entry_d x y h → M.mem y C) ∧
      ∀ x, M.mem x C → Rd_entry_d x x h := by
  obtainₛ (point) h,hf,read := ⟪x ∈ R ↦ y ∈ R |
    (x ∈ C ∧ y = x) ∨ (x ∉ C ∧ y = c)⟫ using J
  case value =>
    intro x xr
    by_cases xc : M.mem x C
    · exact ⟨x,xr,.inl ⟨xc,rfl⟩,fun _ h => h.elim (fun l => l.2.symm) (fun r => (r.1 xc).elim)⟩
    · exact ⟨c,sub c cc,.inr ⟨xc,rfl⟩,fun _ h => h.elim (fun l => (xc l.1).elim) (fun r => r.2.symm)⟩
  refine ⟨h,⟨fn0_of_function_l (ZF.modelsKP Z) hf,?_⟩,?_,?_⟩
  · intro x xr y _ xy i iw
    obtain ⟨n,nw,loc⟩ := localConst x xr
    obtain ⟨m,suc,mw⟩ := real.1.1.2 i iw
    have ow := real.1.isOrdinal (ZF.modelsKP Z)
    have split : ∃ k, M.mem k w ∧ M.MemberSubset n k ∧ M.mem i k := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ow.mem nw) (ow.mem mw) with rfl|nm|mn
      · exact ⟨n,nw,fun _ => id,suc.predecessor_mem⟩
      · exact ⟨m,mw,(ow.mem mw).transitive.memberSubset nm,suc.predecessor_mem⟩
      · exact ⟨n,nw,fun _ => id,(ow.mem nw).transitive m mn i suc.predecessor_mem⟩
    obtain ⟨k,kw,nk,ik⟩ := split
    refine ⟨k,kw,?_⟩
    intro a ar b _ ab near z yz
    have cn := loc a ar (fun j jn => near j (nk j jn))
    rcases ((read x y).mp xy).2 with ⟨xc,rfl⟩|⟨xc,rfl⟩
    · rcases ((read a b).mp ab).2 with ⟨_,rfl⟩|⟨ac,_⟩
      · exact near i ik z yz
      · exact (ac (cn.mp xc)).elim
    · rcases ((read a b).mp ab).2 with ⟨ac,_⟩|⟨_,rfl⟩
      · exact (xc (cn.mpr ac)).elim
      · exact yz
  · intro x y xy
    rcases ((read x y).mp xy).2 with ⟨xc,rfl⟩|⟨_,rfl⟩
    · exact xc
    · exact cc
  · intro x xc
    exact (read x x).mpr ⟨sub x xc,.inl ⟨xc,rfl⟩⟩


theorem gh_unpair_real {w f g c : M.Domain} (idx : Kc_index_d J w f g)
    (cf : Fn0_d w w c) : ∃ a b, Fn0_d w w a ∧ Fn0_d w w b ∧ GhCodePair w f g a b c := by
  obtain ⟨a,ca⟩ := cp0_exists_l (ZF.modelsKP Z) cf idx.fst
  obtain ⟨b,cb⟩ := cp0_exists_l (ZF.modelsKP Z) cf idx.snd
  exact ⟨a,b,ca.1,cb.1,cf,fun _ _ _ _ _ _ _ _ ia ib ic =>
    ⟨(ca.value_l cf idx.fst ic).mp ia,(cb.value_l cf idx.snd ic).mp ib⟩⟩

theorem gh_pair_prefix_components {w n f g a b a' b' x y : M.Domain}
    (idx : Kc_index_d J w f g)
    (af : Fn0_d w w a) (bf : Fn0_d w w b) (af' : Fn0_d w w a') (bf' : Fn0_d w w b')
    (small : M.MemberSubset n w)
    (left : GhCodePair w f g a b x) (right : GhCodePair w f g a' b' y)
    (near : Initial (M := M) n x y) :
    Initial (M := M) n a a' ∧ Initial (M := M) n b b' := by
  have digit i (in' : M.mem i n) :
      ∃ u v, (Rd_entry_d i u a ∧ Rd_entry_d i u a') ∧
        (Rd_entry_d i v b ∧ Rd_entry_d i v b') := by
    have iw := small i in'
    obtain ⟨u,uw,iu⟩ := af.2.1 i iw
    obtain ⟨v,vw,iv⟩ := bf.2.1 i iw
    obtain ⟨u',uw',iu'⟩ := af'.2.1 i iw
    obtain ⟨v',vw',iv'⟩ := bf'.2.1 i iw
    obtain ⟨c,cw,ic⟩ := left.1.2.1 i iw
    have l := left.2 i iw u uw v vw c cw iu iv ic
    have r := right.2 i iw u' uw' v' vw' c cw iu' iv' (near i in' c ic)
    have eqU := (fn0_function_l (ZF.modelsKP Z) idx.fst).1.2 c u u' l.1 r.1
    have eqV := (fn0_function_l (ZF.modelsKP Z) idx.snd).1.2 c v v' l.2 r.2
    exact ⟨u,v,⟨iu,eqU.symm ▸ iu'⟩,⟨iv,eqV.symm ▸ iv'⟩⟩
  constructor
  · intro i in' u iu
    obtain ⟨z,_,⟨iz,ia⟩,_⟩ := digit i in'
    exact (fn0_function_l (ZF.modelsKP Z) af).1.2 i z u iz iu ▸ ia
  · intro i in' v iv
    obtain ⟨_,z,_,⟨iz,ib⟩⟩ := digit i in'
    exact (fn0_function_l (ZF.modelsKP Z) bf).1.2 i z v iz iv ▸ ib

set_option maxHeartbeats 1800000 in
/-- Pairing two outputs of a continuous relabeller defines an actual
continuous map on a single edge code. Construction and continuity are
internal, including nonstandard finite prefixes. -/
theorem gh_continuous_pair_action {w R f g h : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (map : Map (M := M) w R h) :
    ∃ F, Map (M := M) w R F ∧ ∀ a b u v x y,
      M.mem a R → M.mem b R → GhCodePair w f g a b x → Rd_entry_d a u h →
      Rd_entry_d b v h → GhCodePair w f g u v y → Rd_entry_d x y F := by
  let k := ZF.modelsKP Z
  have rf a (ar : M.mem a R) := fn0_of_function_l k ((real.2 a).mp ar)
  have fr a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l k af)
  obtainₛ (point) F,Ff,law := ⟪x ∈ R ↦ y ∈ R |
    ∃ a ∈ R, ∃ b ∈ R, ∃ u ∈ R, ∃ v ∈ R,
      GhCodePair(w,f,g,a,b,x) ∧ rd_entry0_sat_l(a,u,h) ∧ rd_entry0_sat_l(b,v,h) ∧ GhCodePair(w,f,g,u,v,y)⟫ using J
  case value =>
    intro x xr
    obtain ⟨a,b,af,bf,pair⟩ := gh_unpair_real Z idx (rf x xr)
    obtain ⟨u,ur,au⟩ := map.1.2.1 a (fr a af)
    obtain ⟨v,vr,bv⟩ := map.1.2.1 b (fr b bf)
    obtain ⟨y,py⟩ := gh_codePair_exists Z real.1 idx (rf u ur) (rf v vr)
    refine ⟨y,fr y py.1,⟨a,fr a af,b,fr b bf,u,ur,v,vr,pair,au,bv,py⟩,?_⟩
    rintro z ⟨a',ar',b',br',u',_,v',_,pair',au',bv',pz⟩
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx af bf (rf a' ar') (rf b' br') pair pair'
    obtain rfl := (fn0_function_l k map.1).1.2 a u u' au au'
    obtain rfl := (fn0_function_l k map.1).1.2 b v v' bv bv'
    exact gh_pair_unique Z idx (rf u ur) (rf v vr) py pz
  refine ⟨F,⟨fn0_of_function_l k Ff,?_⟩,?_⟩
  · intro x xr y yr xy i iw
    obtain ⟨_,a,ar,b,br,u,ur,v,vr,p,au,bv,q⟩ := (law x y).mp xy
    obtain ⟨m,mw,mu⟩ := map.2 a ar u ur au i iw
    obtain ⟨n,nw,nv⟩ := map.2 b br v vr bv i iw
    have ow := real.1.isOrdinal k
    have common : ∃ t, M.mem t w ∧ M.MemberSubset m t ∧ M.MemberSubset n t := by
      rcases KP.ordinal_trichotomy_l k (ow.mem mw) (ow.mem nw) with rfl|lt|gt
      · exact ⟨m,mw,fun _ => id,fun _ => id⟩
      · exact ⟨n,nw,(ow.mem nw).transitive.memberSubset lt,fun _ => id⟩
      · exact ⟨m,mw,fun _ => id,(ow.mem mw).transitive.memberSubset gt⟩
    obtain ⟨t,tw,mt,nt⟩ := common
    refine ⟨t,tw,?_⟩
    intro s sr z zr sz near c yc
    obtain ⟨_,a',ar',b',br',u',ur',v',vr',p',au',bv',q'⟩ := (law s z).mp sz
    have ⟨aa,bb⟩ := gh_pair_prefix_components Z idx (rf a ar) (rf b br) (rf a' ar') (rf b' br')
      (ow.transitive.memberSubset tw) p p' near
    obtain ⟨j,jw,uj⟩ := (rf u ur).2.1 i iw
    obtain ⟨l,lw,vl⟩ := (rf v vr).2.1 i iw
    obtain ⟨d,dw,zd⟩ := q'.1.2.1 i iw
    have uj' := mu a' ar' u' ur' au' (fun k km => aa k (mt k km)) j uj
    have vl' := nv b' br' v' vr' bv' (fun k kn => bb k (nt k kn)) l vl
    have qc := (idx.read c j l).mp (q.2 i iw j jw l lw c (q.1.bound_l yc).2 uj vl yc)
    have qd := (idx.read d j l).mp (q'.2 i iw j jw l lw d dw uj' vl' zd)
    exact (oc_pair_unique_l J Z qd.2.2 qc.2.2) ▸ zd
  · intro a b u v x y ar br px au bv py
    exact (law x y).mpr ⟨fr x px.1,a,ar,b,br,u,(map.1.bound_l au).2,
      v,(map.1.bound_l bv).2,px,au,bv,py⟩


theorem gh_native_pair_truth {w R f g E P a b c : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ar : M.mem a R) (br : M.mem b R)
    (pair : GhCodePair w f g a b c)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E) :
    Rd_entry_d a b P ↔ M.mem c E := by
  constructor
  · intro h
    obtain ⟨_,_,d,pd,de⟩ := (read a b).mp h
    exact (gh_pair_unique Z idx (fn0_of_function_l (ZF.modelsKP Z) ((real.2 a).mp ar))
      (fn0_of_function_l (ZF.modelsKP Z) ((real.2 b).mp br)) pd pair) ▸ de
  · exact fun ce => (read a b).mpr ⟨ar,br,c,pair,ce⟩

set_option maxHeartbeats 1500000 in
/-- Build a new graph for exactly the protected lower carrier by pulling a
presented graph back along a continuous retraction on its names. The
upper graph need not have a collapse or pass the root decoder. -/
theorem gh_presented_lower_graph {w R θ f g E P T V F C c : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (pres : GhPresented Z w R θ E)
    (source : Fn0_d R V F) (onto : M.IsSetSurjectiveOnto J F R V)
    (tr : M.TransitiveSet T) (tv : M.MemberSubset T V) (cc : M.mem c C)
    (cr : M.MemberSubset C R)
    (localConst : ∀ x, M.mem x R → ∃ n, M.mem n w ∧
      ∀ u, M.mem u R → Initial (M := M) n x u → (M.mem x C ↔ M.mem u C))
    (preimage : ∀ a x, Rd_entry_d a x F → (M.mem a C ↔ M.mem x T))
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b x y, M.mem a C → M.mem b C → Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b P ↔ M.mem x y)) :
    ∃ D Q H, GhPresented Z w R θ D ∧ M.MemberSubset D R ∧ Wc_map_d R Q T H ∧
      (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c D) ∧
      (∀ a b x y, Rd_entry_d a x H → Rd_entry_d b y H → (Rd_entry_d a b Q ↔ M.mem x y)) ∧
      (∀ a x, M.mem a C → Rd_entry_d a x F → Rd_entry_d a x H) := by
  let K := ZF.modelsKP Z
  obtain ⟨h,mp,range,keep⟩ := gh_clopen_name_retraction Z real cr cc localConst
  obtain ⟨H,cp⟩ := cp0_exists_l K mp.1 source
  have fn : Fn0_d R T H := cp.1.retarget_l (fun a x ax => by
    obtain ⟨b,ab,bx⟩ := (cp.entry_l mp.1 source).mp ax
    exact (preimage b x bx).mp (range a b ab))
  have hold a x (ac : M.mem a C) (ax : Rd_entry_d a x F) : Rd_entry_d a x H :=
    (cp.entry_l mp.1 source).mpr ⟨a,keep a ac,ax⟩
  have surj : M.IsSetSurjectiveOnto J H R T := by
    intro x xt
    obtain ⟨a,ar,ax⟩ := onto x (tv x xt)
    exact ⟨a,ar,hold a x ((preimage a x ax).mpr xt) ax⟩
  obtain ⟨D,Q,sub,_,qr,edges,wf⟩ := gh_forward_code Z real idx tr (fn0_function_l K fn) surj
  obtain ⟨G,mg,pairmap⟩ := gh_continuous_pair_action Z real idx mp
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have fr a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  have red : Reduces (M := M) w R D E := by
    refine ⟨G,mg,?_⟩
    intro s sr t _ st
    obtain ⟨a,b,af,bf,ps⟩ := gh_unpair_real Z idx (rf s sr)
    obtain ⟨u,ur,au⟩ := mp.1.2.1 a (fr a af)
    obtain ⟨v,vr,bv⟩ := mp.1.2.1 b (fr b bf)
    obtain ⟨t',pt⟩ := gh_codePair_exists Z real.1 idx (rf u ur) (rf v vr)
    have st' := pairmap a b u v s t' (fr a af) (fr b bf) ps au bv pt
    obtain rfl := (fn0_function_l K mg.1).1.2 s t t' st st'
    obtain ⟨x,_,ux⟩ := source.2.1 u ur
    obtain ⟨y,_,vy⟩ := source.2.1 v vr
    have ax := (cp.entry_l mp.1 source).mpr ⟨u,au,ux⟩
    have by' := (cp.entry_l mp.1 source).mpr ⟨v,bv,vy⟩
    exact (gh_native_pair_truth Z real idx (fr a af) (fr b bf) ps qr).symm.trans
      ((edges a b x y ax by').trans
        ((edge u v x y (range a u au) (range b v bv) ux vy).symm.trans
          (gh_native_pair_truth Z real idx ur vr pt read)))
  obtain ⟨I,is⟩ := ZF.fseq_space_exists_l J Z real.1 w
  have presented := gh_presented_down Z real ad dc th is pres
    ((gh_signed_iff_either_reduces Z real is sub).mpr (.inl red))
  exact ⟨D,Q,H,presented,sub,wf,qr,edges,hold⟩


/-- Only the lower frame, not the upper presented graph, must be ready.
The marked anchors are inherited along the retraction from the same
actual name values. -/
theorem gh_decoder_of_presented_low_block {w R θ f g x E P T V F C c A S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R) (pres : GhPresented Z w R θ E)
    (source : Fn0_d R V F) (onto : M.IsSetSurjectiveOnto J F R V)
    (tr : M.TransitiveSet T) (tv : M.MemberSubset T V) (cc : M.mem c C)
    (cr : M.MemberSubset C R)
    (localConst : ∀ x, M.mem x R → ∃ n, M.mem n w ∧
      ∀ u, M.mem u R → Initial (M := M) n x u → (M.mem x C ↔ M.mem u C))
    (preimage : ∀ a x, Rd_entry_d a x F → (M.mem a C ↔ M.mem x T))
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v, M.mem a C → M.mem b C → Rd_entry_d a u F → Rd_entry_d b v F →
      (Rd_entry_d a b P ↔ M.mem u v))
    (anchors : GhLiteralAnchors (M := M) w R f g F)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (point : GhNativeRootDecoder (M := M) T x φ) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨D,Q,H,pres',dr,wf,qr,qrEdge,hold⟩ :=
    gh_presented_lower_graph Z real ad dc th idx pres source onto tr tv cc cr localConst preimage read edge
  have all : M.MemberSubset R T := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tr R (tr S st R (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))))
  have literal : GhLiteralAnchors (M := M) w R f g H := by
    intro y a yr ya
    have ax := anchors y a yr ya
    exact hold a y ((preimage a y ax).mpr (all y yr)) ax
  exact ⟨φ,cl,D,gh_trace_of_native_decoder_data Z real dc idx xr dr φ cl
    ⟨Q,T,H,A,S,wf,qr,qrEdge,literal,ar,seed,⟨st,ready⟩,point⟩,pres'⟩

set_option maxHeartbeats 1800000 in
/-- Directed vote corollary. A bounded clopen lower block can be cut out
of a single presented word and re-presented with the exact original root
test, without assigning any structural property to the rest of its graph. -/
theorem gh_decoder_of_directed_low_block {w R θ f g x E P T V F C c A S D G X U h stage α : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (source : Wc_map_d R α V F)
    (ge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b α ↔ M.mem u v))
    (old : ∀ a b, Rd_entry_d a b α ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (chart : GhPointwiseChart Z w R θ P D G)
    (vote : GhActualVote (M := M) w R P G E X U h)
    (tail : GhSliceLarge (M := M) U R G h (fun Y => M.MemberSubset stage Y ∧ M.MemberSubset Y E))
    (bound : ∀ a b, M.mem a C → M.mem b C → Rd_entry_d a b α →
      ∃ t, GhCodePair w f g a b t ∧ M.mem t stage)
    (tr : M.TransitiveSet T) (tv : M.MemberSubset T V) (cc : M.mem c C)
    (cr : M.MemberSubset C R)
    (localConst : ∀ x, M.mem x R → ∃ n, M.mem n w ∧
      ∀ u, M.mem u R → Initial (M := M) n x u → (M.mem x C ↔ M.mem u C))
    (preimage : ∀ a x, Rd_entry_d a x F → (M.mem a C ↔ M.mem x T))
    (anchors : GhLiteralAnchors (M := M) w R f g F)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (st : M.mem S T) (ready : GhReadyAt (M := M) S T st)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (point : GhNativeRootDecoder (M := M) T x φ) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨space,_,_,cols⟩ := chart
  obtain ⟨⟨n,nw,xs⟩,u,_,_,map,_⟩ := vote
  obtain ⟨d,Y,dx,sl,sy,ye⟩ := gh_slice_witness Z u tail
  have pres := gh_presented_slice Z real ad dc th map (cols d (gh_words_inside Z space nw xs d dx)) sl
  obtain ⟨Q,_,qr⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := Y)
  have edge a b u v (ac : M.mem a C) (bc : M.mem b C)
      (au : Rd_entry_d a u F) (bv : Rd_entry_d b v F) :
      Rd_entry_d a b Q ↔ M.mem u v := by
    refine Iff.trans ?_ (ge a b u v au bv)
    constructor
    · intro q
      obtain ⟨ar,br,t,pt,ty⟩ := (qr a b).mp q
      exact (old a b).mpr ⟨ar,br,t,pt,ye t ty⟩
    · intro e
      obtain ⟨t,pt,ts⟩ := bound a b ac bc e
      exact (qr a b).mpr ⟨cr a ac,cr b bc,t,pt,sy t ts⟩
  exact gh_decoder_of_presented_low_block Z real ad dc th idx xr pres source.function source.onto
    tr tv cc cr localConst preimage qr edge anchors ar seed st ready φ cl point

#print axioms gh_clopen_name_retraction
#print axioms gh_continuous_pair_action
#print axioms gh_presented_lower_graph
#print axioms gh_decoder_of_presented_low_block
#print axioms gh_decoder_of_directed_low_block
end UltimateL.Intro.RankMarker
