import ColumnZhuStableReconstruct
import FixedMinimalShared
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame
variable {M N O:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (V:O.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => ZF.modelsKP W
set_option maxHeartbeats 4000000

structure ZhuStableDeck (M:Structure.{0}) where
  P:M.Domain
  L:M.Domain
  b:M.Domain
  p:M.Domain
  τ:M.Domain
  a:M.Domain
  R:M.Domain
  x:M.Domain
  f:M.Domain
  g:M.Domain
  order:Cond_order_d M P L P
  bp:M.mem b P
  pp:M.mem p P
  top:∀q,M.mem q P→Rd_entry_d q b L
  nt:Name_d M P τ

def ZhuDeckCandidate (φ:Formula 1 4) (d:ZhuStableDeck M) (β E:M.Domain):Prop:=
  ZhuStableCandidate φ d.P d.L d.b d.p d.τ d.a d.R d.x d.f d.g β E

def ZhuDeckLeast (φ:Formula 1 4) (d:ZhuStableDeck M) (β E:M.Domain):Prop:=
  ZhuStableLeast φ d.P d.L d.b d.p d.τ d.a d.R d.x d.f d.g β E

def ZhuDeckSupply (φ:Formula 1 4) (d:ZhuStableDeck M) (β:M.Domain)
    (S:M.Domain→Prop):Prop:=
  ∀q,Below_d M d.P d.L d.P q d.p→
    Nonempty (ZhuJointTrace Z φ d.P d.L d.τ d.a β d.R q S)

include V in
theorem zhu_stable_shared_trace_eq (i:FullMap M O)(j:FullMap N O)
    {R E:M.Domain}{R' B:N.Domain}
    (r:i.map R=j.map R')(es:M.MemberSubset E R)(bs:N.MemberSubset B R')
    (read:∀y,N.mem y R'→(N.mem y B↔O.mem (j.map y) (i.map E))):
    i.map E=j.map B:=by
  apply V.1.eq_of_same_members
  intro t
  constructor
  · intro te
    obtain ⟨x,xe,xt⟩:=(i.full E t).mp te
    have tr:O.mem t (j.map R'):=r▸(xt▸i.mem.mpr (es x xe))
    obtain ⟨y,yr,yt⟩:=(j.full R' t).mp tr
    exact yt▸j.mem.mpr ((read y yr).mpr (yt.symm▸te))
  · intro tb
    obtain ⟨y,yb,yt⟩:=(j.full B t).mp tb
    exact yt▸(read y (bs y yb)).mp yb

include Z W V in
theorem zhu_stable_deck_witness (i:FullMap M O)(j:FullMap N O)
    (d:ZhuStableDeck M)(d':ZhuStableDeck N)
    (r:i.map d.R=j.map d'.R)(xx:i.map d.x=j.map d'.x)
    (ff:i.map d.f=j.map d'.f)(gg:i.map d.g=j.map d'.g)
    {E:M.Domain}{B:N.Domain}(eq:i.map E=j.map B)
    (bs:N.MemberSubset B d'.R)(hit:ZhuFixedWitness E d.R d.x d.f d.g):
    ZhuFixedWitness B d'.R d'.x d'.f d'.g:=by
  refine ⟨bs,(fixed_truth_shared V W j d'.R d'.x d'.f d'.g B).mpr ?_⟩
  rw [←r,←xx,←ff,←gg,←eq]
  exact (fixed_truth_shared V Z i d.R d.x d.f d.g E).mp hit.2

include Z W V in
/-- The fixed one-order stable minimum transport. The supplies are
joint-generic actual whole trace witnesses (not source E in the target).
At each earlier target candidate, reverse transport uses only the rank
already present in the source initial segment. -/
theorem zhu_stable_min_transfer (φ:Formula 1 4)(cl:φ.FreeClosed)
    (i:FullMap M O)(j:FullMap N O)(d:ZhuStableDeck M)(d':ZhuStableDeck N)
    (r:i.map d.R=j.map d'.R)(xx:i.map d.x=j.map d'.x)
    (ff:i.map d.f=j.map d'.f)(gg:i.map d.g=j.map d'.g)
    {β E:M.Domain}{β':N.Domain}(be:i.map β=j.map β')
    (least:ZhuDeckLeast φ d β E)
    (forward:ZhuDeckSupply W φ d' β' (fun y=>O.mem (j.map y) (i.map E)))
    (reverse:∀γ γ' B,M.mem γ β→N.mem γ' β'→i.map γ=j.map γ'→
      ZhuDeckCandidate φ d' γ' B→
      ZhuDeckSupply Z φ d γ (fun x=>O.mem (i.map x) (j.map B))):
    ∃B,i.map E=j.map B∧ZhuDeckLeast φ d' β' B:=by
  obtain ⟨B,bs,read,force⟩:=zhu_stable_reconstruct W φ cl d'.order d'.bp d'.pp d'.top d'.nt
    (fun y=>O.mem (j.map y) (i.map E)) forward
  have eq:=zhu_stable_shared_trace_eq V i j r least.1.2.1.1 bs (fun y yr=>
    (read y).trans ⟨fun h=>h.2,fun h=>⟨yr,h⟩⟩)
  have oβ:= (image_ordinal_kp_iff_l i.map i.inj i.full K (ZF.modelsKP V)).mp least.1.1
  have ob':N.IsOrdinal β':=(image_ordinal_kp_iff_l j.map j.inj j.full I (ZF.modelsKP V)).mpr (be▸oβ)
  have good:=zhu_stable_deck_witness Z W V i j d d' r xx ff gg eq bs least.1.2.1
  refine ⟨B,eq,⟨ob',good,force⟩,?_⟩
  intro γ' γβ' D dc
  obtain ⟨γ,γβ,ge⟩:=(i.full β (j.map γ')).mp (be.symm▸j.mem.mpr γβ')
  obtain ⟨A,as,ar,af⟩:=zhu_stable_reconstruct Z φ cl d.order d.bp d.pp d.top d.nt
    (fun x=>O.mem (i.map x) (j.map D)) (reverse γ γ' D γβ γβ' ge dc)
  have de:=zhu_stable_shared_trace_eq V j i r.symm dc.2.1.1 as (fun x xr=>
    (ar x).trans ⟨fun h=>h.2,fun h=>⟨xr,h⟩⟩)
  have ag:=zhu_stable_deck_witness W Z V j i d' d r.symm xx.symm ff.symm gg.symm de as dc.2.1
  exact least.2 γ γβ A ⟨least.1.1.mem γβ,ag,af⟩

#print axioms zhu_stable_shared_trace_eq
#print axioms zhu_stable_deck_witness
#print axioms zhu_stable_min_transfer
end UltimateL.RouteCol
