import ColumnDirectPacketCarrier
import ColumnFixedJaCert
import ColumnFactorFiniteSeedRelative
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

structure VpDirectSystem (D U V F X a o C Q h B:M.Domain) : Prop where
  ultra:Maximal_d (ℳ:=M) D U
  fn:M.IsSetFunctionFromTo J F D C
  secs:RelSectionSet D F V X
  cover:∀d Y,Rd_entry_d d Y F→M.MemberSubset Y V
  od:∀d Y y,Rd_entry_d d Y F→M.mem y Y→∃p,KPair_d M p a d∧Ob_d p y
  trans:∀d Y,Rd_entry_d d Y F→M.TransitiveSet Y
  zero:∀d Y,Rd_entry_d d Y F→M.mem o Y
  read:VpDirectRead U X Q h B

include Z in
theorem vp_direct_los_pred {D U V F X a o C Q h B:M.Domain}
    (sys:VpDirectSystem Z D U V F X a o C Q h B)
    {n:Nat} {φ:Formula 1 n} (de:φ.IsDelta0) (cl:φ.FreeClosed)
    (fs ss:Fin n→M.Domain) (vals:∀i,VpDirectValue Q h (fs i) (ss i))
    {P:(Fin n→M.Domain)→Prop}
    (law:∀u free,Formula.satisfies (⟨u,free⟩:Env M n) φ↔P u):
    GroundLarge (M.mem · U) (fun d=>∃u:Fin n→M.Domain,(∀i,Rd_entry_d d (u i) (fs i))∧P u)↔P ss := by
  have h:=vp_direct_los_delta Z sys.ultra sys.fn sys.secs sys.cover sys.od sys.trans sys.zero sys.read de cl fs ss vals (fun _=>o)
  have eq d:GroundTruthAt φ fs d↔∃u:Fin n→M.Domain,(∀i,Rd_entry_d d (u i) (fs i))∧P u:=
    exists_congr fun u=>and_congr_right fun _=>law u (fun _=>d)
  exact ⟨fun ⟨p,pu,hit⟩=>(law ss _).mp (h.mp ⟨p,pu,fun d dp=>(eq d).mpr (hit d dp)⟩),
    fun hs=>by
      obtain ⟨p,pu,hit⟩:=h.mpr ((law ss _).mpr hs)
      exact ⟨p,pu,fun d dp=>(eq d).mp (hit d dp)⟩⟩

include Z in
theorem vp_direct_ja {D U V F X a o C Q h B s t y c S T Y E:M.Domain}
    (sys:VpDirectSystem Z D U V F X a o C Q h B)
    (sv:VpDirectValue Q h s S) (tv:VpDirectValue Q h t T)
    (yv:VpDirectValue Q h y Y) (cv:VpDirectValue Q h c E)
    (local':GroundLarge (M.mem · U) (fun d=>∃s' t' y' c',
      Rd_entry_d d s' s∧Rd_entry_d d t' t∧Rd_entry_d d y' y∧Rd_entry_d d c' c∧FixedJaCert s' t' y' c')):
    Ja_d S T Y := by
  let φ:Formula 1 4:=fixedJaCert_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have de:φ.IsDelta0:=fixedJaCert_delta _ _ _ _
  have cl:φ.FreeClosed:=fixedJaCert_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  let fs:Fin 4→M.Domain:=fun i=>[s,t,y,c].get i
  let ss:Fin 4→M.Domain:=fun i=>[S,T,Y,E].get i
  have vals:∀i,VpDirectValue Q h (fs i) (ss i):=Fin.cases sv (Fin.cases tv (Fin.cases yv (Fin.cases cv (fun i=>i.elim0))))
  have law (u:Fin 4→M.Domain) free:Formula.satisfies (⟨u,free⟩:Env M 4) φ↔FixedJaCert (u 0) (u 1) (u 2) (u 3):=by
    simp only [φ,fixedJaCert_sat_l Z];rfl
  apply fixedJaCert_value Z
  apply (vp_direct_los_pred Z sys de cl fs ss vals law).mp
  obtain ⟨p,pu,hit⟩:=local'
  refine ⟨p,pu,fun d dp=>?_⟩
  obtain ⟨s',t',y',c',sd,td,yd,cd,cert⟩:=hit d dp
  exact ⟨fun i=>[s',t',y',c'].get i,
    Fin.cases sd (Fin.cases td (Fin.cases yd (Fin.cases cd (fun i=>i.elim0)))),cert⟩

include Z in
theorem vp_direct_finite_seed {D U V F X a o C Q h B s t x z S T Y E:M.Domain}
    (sys:VpDirectSystem Z D U V F X a o C Q h B)
    (sv:VpDirectValue Q h s S) (tv:VpDirectValue Q h t T)
    (xv:VpDirectValue Q h x Y) (zv:VpDirectValue Q h z E)
    (local':GroundLarge (M.mem · U) (fun d=>∃s' t' x' z',
      Rd_entry_d d s' s∧Rd_entry_d d t' t∧Rd_entry_d d x' x∧Rd_entry_d d z' z∧FactorFiniteSeed s' x' t' z')):
    FactorFiniteSeed S Y T E := by
  let φ:Formula 1 4:=factorFiniteSeed_m (.bound 0) (.bound 2) (.bound 1) (.bound 3)
  have de:φ.IsDelta0:=factorFiniteSeed_delta _ _ _ _
  have cl:φ.FreeClosed:=factorFiniteSeed_m_freeClosed _ _ _ _ rfl rfl rfl rfl
  let fs:Fin 4→M.Domain:=fun i=>[s,t,x,z].get i
  let ss:Fin 4→M.Domain:=fun i=>[S,T,Y,E].get i
  have vals:∀i,VpDirectValue Q h (fs i) (ss i):=Fin.cases sv (Fin.cases tv (Fin.cases xv (Fin.cases zv (fun i=>i.elim0))))
  have law (u:Fin 4→M.Domain) free:Formula.satisfies (⟨u,free⟩:Env M 4) φ↔FactorFiniteSeed (u 0) (u 2) (u 1) (u 3):=by
    simp only [φ,factorFiniteSeed_sat_l Z.1];rfl
  apply (vp_direct_los_pred Z sys de cl fs ss vals law).mp
  obtain ⟨p,pu,hit⟩:=local'
  refine ⟨p,pu,fun d dp=>?_⟩
  obtain ⟨s',t',x',z',sd,td,xd,zd,cert⟩:=hit d dp
  exact ⟨fun i=>[s',t',x',z'].get i,
    Fin.cases sd (Fin.cases td (Fin.cases xd (Fin.cases zd (fun i=>i.elim0)))),cert⟩

#print axioms vp_direct_los_pred
#print axioms vp_direct_ja
#print axioms vp_direct_finite_seed
end UltimateL.RouteCol

