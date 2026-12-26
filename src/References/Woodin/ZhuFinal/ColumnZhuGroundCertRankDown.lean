import ColumnZhuGTGRankContinuation
import ColumnZhuGTGDeckRankDown
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(e:FullMap M N)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000

/-- The fixed ground certificate law descends to a genuine lower model
containing its finite ordinal decoder rows. Both BAD ranks are rebuilt
by the existing actual well-founded tree receiver, rather than using
elementarity of an arbitrary rank. -/
theorem zhu_gtg_cert_law_fixed_down
    {U w z L P Q C F T NP one cr cd S k l m U0 B0:M.Domain}
    (rows:VpPairPacket W (e.map U) (e.map S) (e.map k)∧
      VpPairPacket W (e.map k) (e.map L) (e.map l)∧
      VpPairPacket W (e.map l) (e.map U0) (e.map m)∧
      VpPairPacket W (e.map m) (e.map B0) (e.map one))
    (ze:∀a,¬M.mem a z)
    (law:ZhuGTGCertLaw W (e.map U) (e.map w) (e.map z) (e.map L) (e.map P) (e.map Q)
      (e.map C) (e.map F) (e.map T) (e.map NP) (e.map one) (e.map cr) (e.map cd)):
    ZhuGTGCertLaw Z U w z L P Q C F T NP one cr cd:=by
  have de:=zhu_gtg_deck_decode_fixed_down W Z e rows law.1 law.2.1
  obtain ⟨be⟩:=(zhu_bad_pack_exists_read W (F:=e.map F)).mp law.2.2.2.2.1
  obtain ⟨bs⟩:=(zhu_bad_pack_exists_read W (F:=e.map F)).mp law.2.2.2.2.2
  obtain ⟨d,dl,dp,dq,dc,df,dt,dn,do',dr,dd⟩:=zhu_checked_cert_down Z W e de law.2.1 ze
    (e.mem.mp law.2.2.1) be bs
  have on:∃u,M.mem u d.one:=by
    obtain ⟨a,aa⟩:=law.2.1.2.2.2
    obtain ⟨b,bb,_⟩:=(e.full one a).mp aa
    exact ⟨b,do'.symm ▸ bb⟩
  simpa only [dl,dp,dq,dc,df,dt,dn,do',dr,dd] using zhu_gtg_cert_law Z d on

#print axioms zhu_gtg_cert_law_fixed_down
end UltimateL.RouteCol
