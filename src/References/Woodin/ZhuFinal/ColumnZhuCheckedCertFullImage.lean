import ColumnZhuGTGPointset
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M E:Structure.{0}}(Z:M.Models ZF)(W:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "KW" => ZF.modelsKP W
set_option maxHeartbeats 5500000

/-- Exact checked certificate deck under a full all-ordinal map,
including both actual BAD rank proofs and the same literal fields. -/
noncomputable def zhu_checked_cert_full_image {w U z:M.Domain}
    (d:ZhuCheckedCertDeck Z w U z)
    (all:∀a,E.IsOrdinal a→∃b,M.IsOrdinal b∧e.map b=a):
    ZhuCheckedCertDeck W (e.map w) (e.map U) (e.map z):=
  ⟨e.map d.lam,e.map d.P,e.map d.Q,e.map d.C,e.map d.F,e.map d.T,
    e.map d.NP,e.map d.one,e.map d.cr,e.map d.cd,zhu_deck_decode_image Z W e all d.decode,
    image_omega_kp_l e.map e.inj e.full Z KW d.hw,
    (KP.kp_ord_image_l K KW e.map e.inj e.full).mp d.ol,
    zhu_npair_image Z W e d.np,zhu_global_cert_frame_image Z W e d.frame,
    image_fseq_l Z W e.map e.inj e.full d.hw (image_omega_kp_l e.map e.inj e.full Z KW d.hw) d.words,
    image_tree_l e.map e.inj e.full d.tree,e.mem.mpr d.zw,e.mem.mpr d.oneMem,
    (fun h=>d.ne (e.inj h)),zhu_bad_rank_pack_image Z W e d.hw d.badEq,
    zhu_bad_rank_pack_image Z W e d.hw d.badStrict⟩

#print axioms zhu_checked_cert_full_image
end UltimateL.RouteCol
