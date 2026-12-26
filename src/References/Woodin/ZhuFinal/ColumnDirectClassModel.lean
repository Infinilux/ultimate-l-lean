import ColumnDirectClassConstants
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

set_predicate VpPacketSeed / vp_packet_seed_m (cf x d T) in M using Z.1 :=
  ⟪∃S p,rd_entry0_sat_l(d,S,cf)∧pair0_sat_l(p,S,x)∧tc_sat_l(p,T)⟫

include Z in
theorem vp_class_seed_section {w cf x D A a U o:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U):
    ∃tsec,VpClassSection cf x D tsec∧∀d T,Rd_entry_d d T tsec→VpPacketSeed cf x d T := by
  let ψ:BinarySchema 2:=⟨closedₛ vp_packet_seed_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ:Env M 2:=⟨fun i=>[cf,x].get i,fun _=>x⟩
  have read d T:ψ.denote ρ d T↔VpPacketSeed cf x d T:=by
    simp only [ψ,ρ,schema_eval,vp_packet_seed_sat_l Z];rfl
  have supply d (dd:M.mem d D):∃T,ψ.denote ρ d T:=by
    obtain ⟨S,_,ds⟩:=base.cfFn.2.2 d dd
    obtain ⟨T,p,pp,tc⟩:=seed_exists Z S x
    exact ⟨T,(read d T).mpr ⟨S,p,ds,pp,tc⟩⟩
  have loc d T (_dd:M.mem d D) (yes:ψ.denote ρ d T):VpPacketLocal cf x d T:=by
    obtain ⟨S,p,ds,pp,tc⟩:=(read d T).mp yes
    exact ⟨S,p,T,ds,pp,tc,la_seed_l T (ZF.models_kpi_l Z)⟩
  obtain ⟨V,t,tf,tr,tl⟩:=vp_direct_collect_section Z base.hw base.xf base.pair base.cfFn base.ord ψ ρ supply loc
  exact ⟨t,⟨V,fn0_of_function_l K tf,tl⟩,fun d T dt=>(read d T).mp (tr d T dt)⟩

def VpClassHas (cf x D a U o b:M.Domain):Prop := ∃ f,VpClassValue Z cf x D a U o f b

include Z in
theorem vp_class_transitive {cf x D a U o b c:M.Domain}
    (bc:VpClassHas Z cf x D a U o b) (cb:M.mem c b):
    VpClassHas Z cf x D a U o c := by
  obtain ⟨f,V,C,F,X,Q,h,B,vt,ov,sys,car,fb⟩:=bc
  obtain ⟨g,gx,gb⟩:=sys.read.onto c (sys.read.trans b (sys.read.bounds f b fb).2 c cb)
  exact ⟨g,V,C,F,X,Q,h,B,vt,ov,sys,car,gb⟩

noncomputable def vpClassModel {w cf x D A a U o:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U):Structure.{0} where
  Domain:={b:M.Domain // VpClassHas Z cf x D a U o b}
  mem u v := M.mem u.val v.val
  nonempty:=by
    obtain ⟨b,bv⟩:=vp_class_value_exists Z base (vp_class_carrier_packet Z base)
    exact ⟨⟨b,cf,bv⟩⟩

include Z in
theorem vp_class_full {w cf x D A a U o:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U):
    ∀b:(vpClassModel Z base).Domain,∀c:M.Domain,M.mem c b.val ↔
      ∃z:(vpClassModel Z base).Domain,(vpClassModel Z base).mem z b∧z.val=c := by
  intro b c
  exact ⟨fun h=>⟨⟨c,vp_class_transitive Z b.property h⟩,h,rfl⟩,fun ⟨z,h,eq⟩=>eq ▸ h⟩

noncomputable def vpClassMap {w cf x D A a U o:M.Domain}
    (base:VpDirectBase Z w x cf D A a o U):FullMap (vpClassModel Z base) M :=
  ⟨Subtype.val,fun _ _ eq=>Subtype.ext eq,vp_class_full Z base⟩

#print axioms vp_class_seed_section
#print axioms vp_class_transitive
#print axioms vp_class_full
end UltimateL.RouteCol

