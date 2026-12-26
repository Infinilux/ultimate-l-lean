import ColumnReadyConeComparatorBound
import UBRelativeQuotient
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1500000

theorem vp_response_play_unique {w R σ r r' x L H : M.Domain}
    (real : Baire_d I w R) (clock : Turns Z w L H)
    (sf : M.IsSetFunction I σ)
    (rr : M.mem r R) (rr' : M.mem r' R)
    (xf : M.IsSetFunctionFromTo I x w w)
    (l : Re_d I L r x) (l' : Re_d I L r' x)
    (f : Gm_follows_d I false w σ r) (f' : Gm_follows_d I false w σ r') : r=r' := by
  have rf := (real.2 r).mp rr
  have rf' := (real.2 r').mp rr'
  obtainₛ D,dr := ⟪n∈w | ∃a b,rd_entry0_sat_l(n,a,r)∧rd_entry0_sat_l(n,b,r')∧a≠b⟫
  have empty : ∀n,¬M.mem n D := by
    intro n nd
    obtain ⟨m,md,min⟩ := (real.1.isOrdinal K).wellOrder.least D
      (fun k kd=>((dr k).mp kd).1) ⟨n,nd⟩
    obtain ⟨mw,a,b,ma,mb,diff⟩ := (dr m).mp md
    obtain ⟨h,hf,xc,_⟩ := ds_prefix_l I Z real.1 rf mw
    obtain ⟨h',hf',yc,_⟩ := ds_prefix_l I Z real.1 rf' mw
    have agree : h=h' := by
      apply (fn0_of_function_l K hf).ext_l Z.1 (fn0_of_function_l K hf')
      intro i im
      obtain ⟨u,_,iu⟩ := hf.2.2 i im
      obtain ⟨v,_,iv⟩ := hf'.2.2 i im
      have ux := ((xc.2 i u).mp iu).2
      have vy := ((yc.2 i v).mp iv).2
      have eq : u=v := Classical.byContradiction fun ne=>by
        have iw := (real.1.isOrdinal K).transitive m mw i im
        have iD := (dr i).mpr ⟨iw,u,v,ux,vy,ne⟩
        exact (min i iD).elim
          (fun e=>(real.1.isOrdinal K).wellOrder.linear.irrefl m mw (Z.1.eq_of_same_members m i e ▸ im))
          (fun mi=>(real.1.isOrdinal K).wellOrder.linear.irrefl m mw
            (((real.1.isOrdinal K).mem mw).transitive i im m mi))
      exact ⟨u,iu,eq.symm ▸ iv⟩
    subst h'
    obtain ⟨i,iw,case⟩ := clock.cover m mw
    rcases case with im|im
    · exact diff (xf.1.2 i a b ((l.2 i a).mpr ⟨m,im,ma⟩) ((l'.2 i b).mpr ⟨m,im,mb⟩))
    · exact diff (sf.2 h a b (f m mw (clock.odd i m im) h xc a ma) (f' m mw (clock.odd i m im) h yc b mb))
  apply (fn0_of_function_l K rf).ext_l Z.1 (fn0_of_function_l K rf')
  intro i iw
  obtain ⟨a,_,ia⟩ := rf.2.2 i iw
  obtain ⟨b,_,ib⟩ := rf'.2.2 i iw
  have eq : a=b := Classical.byContradiction fun ne=>empty i ((dr i).mpr ⟨iw,a,b,ia,ib,ne⟩)
  exact ⟨a,ia,eq.symm ▸ ib⟩

#print axioms vp_response_play_unique
end UltimateL.RouteCol
