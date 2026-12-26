import ColumnZhuRankSourceData
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(j:FullMap M N)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KN" => ZF.modelsKP W
set_option maxHeartbeats 8500000
set_option maxRecDepth 6500

/-- In a genuine full rank range, the actual 30 upper source fields
can all be read literally. The only finite unbounded decoder
witnesses additionally pinned are the true six ordinal rows and the
two true low construction ordinals. -/
theorem zhu_gtg_rank_source_capture {D:N.Domain}
    (range:∀x,N.mem x D↔∃b,j.map b=x)
    (v:Fin 30→N.Domain)(vD:∀i,N.mem (v i) D)
    {R source:M.Domain}
    (read:ZhuGTGSourceInnerRead W v (j.map R) (j.map source))
    {S k l m U0 B0 α β:N.Domain}
    (rows:VpPairPacket W (v 18) S k∧VpPairPacket W k (v 20) l∧
      VpPairPacket W l U0 m∧VpPairPacket W m B0 (v 8))
    (rowD:N.mem S D∧N.mem k D∧N.mem l D∧N.mem m D∧N.mem U0 D∧N.mem B0 D)
    (pins:EffQLowPins (v 19) (v 1) (v 2) α β)(aD:N.mem α D)(bD:N.mem β D):
    ∃u:Fin 30→M.Domain,(∀i,j.map (u i)=v i)∧Nonempty (ZhuRankSourceData Z W j u R source):=by
  have pre i:∃b,j.map b=v i:=(range _).mp (vD i)
  let u:Fin 30→M.Domain:=fun i=>(pre i).choose
  have eq i:j.map (u i)=v i:=(pre i).choose_spec
  have eg:(fun i=>j.map (u i))=v:=funext eq
  have read0:ZhuGTGSourceInnerRead W (fun i=>j.map (u i)) (j.map R) (j.map source):=eg.symm ▸ read
  obtain ⟨S0,eS⟩:=(range _).mp rowD.1
  obtain ⟨k0,ek⟩:=(range _).mp rowD.2.1
  obtain ⟨l0,el⟩:=(range _).mp rowD.2.2.1
  obtain ⟨m0,em⟩:=(range _).mp rowD.2.2.2.1
  obtain ⟨U1,eU⟩:=(range _).mp rowD.2.2.2.2.1
  obtain ⟨B1,eB⟩:=(range _).mp rowD.2.2.2.2.2
  obtain ⟨a0,ea⟩:=(range _).mp aD
  obtain ⟨b0,eb⟩:=(range _).mp bD
  have ps:EffQLowPins (j.map (u 19)) (j.map (u 1)) (j.map (u 2)) (j.map a0) (j.map b0):=by
    rw [eq,eq,eq,ea,eb];exact pins
  have rr:VpPairPacket W (j.map (u 18)) (j.map S0) (j.map k0)∧
      VpPairPacket W (j.map k0) (j.map (u 20)) (j.map l0)∧
      VpPairPacket W (j.map l0) (j.map U1) (j.map m0)∧
      VpPairPacket W (j.map m0) (j.map B1) (j.map (u 8)):=by
    rw [eq,eS,ek,eq,el,eU,em,eB,eq];exact rows
  have fr:=read0.2.2.2.2.2.2.2.1
  have ze:∀x,¬M.mem x (u 19):=fun x hx=>fr.1 (j.map x) (j.mem.mpr hx)
  have cl:=zhu_gtg_cert_law_fixed_down Z W j rr ze read0.2.2.1
  obtain ⟨U2,B2,rw,hwu,ol,pp,qp,cp,fs,tr,nr,rf,df,rmap,dmap⟩:=cl.1
  exact ⟨u,eq,zhu_gtg_rank_source_data Z W j hwu cl read0 ps⟩

#print axioms zhu_gtg_rank_source_capture
end UltimateL.RouteCol
