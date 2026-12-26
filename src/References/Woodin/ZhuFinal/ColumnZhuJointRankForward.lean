import ColumnZhuGlobalCertRankImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N E:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(ZE:E.Models ZF)
set_option maxHeartbeats 5000000

structure ZhuJointCertDeck (M:Structure.{0})(Z:M.Models ZF) where
  w:M.Domain
  lam:M.Domain
  P:M.Domain
  Q:M.Domain
  C:M.Domain
  rmap:M.Domain
  dmap:M.Domain
  F:M.Domain
  T:M.Domain
  NP:M.Domain
  one:M.Domain
  y:M.Domain
  hw:M.IsOmega w
  ol:M.IsOrdinal lam
  np:Npair_d (kp_pair_l (ZF.modelsKP Z)) w NP
  frame:ZhuGlobalCertFrame Z w lam P Q C rmap dmap
  words:Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w C F
  tree:Tree_d F T
  yf:M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) y w w

def ZhuJointCertDeck.Hit (d:ZhuJointCertDeck M Z)(r a:M.Domain):Prop:=
  ZhuGlobalCertRank Z d.w d.NP d.one d.C d.F d.T d.rmap d.dmap d.y r a

/-- A joint ambient has the same generic-real y, the same finite
arithmetic indices and the actual tower ordinal-label map. The
target tree's BAD ranks are actual in that ambient. -/
structure ZhuJointCertBridge (i:FullMap M E)(j:FullMap N E)
    (d:ZhuJointCertDeck M Z)(d':ZhuJointCertDeck N W) where
  omega:i.map d.w=j.map d'.w
  np:i.map d.NP=j.map d'.NP
  one:i.map d.one=j.map d'.one
  y:i.map d.y=j.map d'.y
  f:E.Domain
  ep:E.Domain
  eq:E.Domain
  ec:E.Domain
  lift:ZhuCertLift ZE (j.map d'.w) (i.map d.lam) (i.map d.P) (i.map d.Q) (i.map d.C)
    (j.map d'.lam) (j.map d'.P) (j.map d'.Q) (j.map d'.C) f ep eq ec
  nodes:∀r s,E.mem r (i.map d.T)→E.mem s (j.map d'.F)→
    Fseq_recode_d (kp_pair_l (ZF.modelsKP ZE)) ec r s→E.mem s (j.map d'.T)
  R:E.Domain
  real:Baire_d (kp_pair_l (ZF.modelsKP ZE)) (j.map d'.w) R
  dc:Dc_d (kp_pair_l (ZF.modelsKP ZE)) (j.map d'.w)
  z:E.Domain
  zw:E.mem z (j.map d'.w)
  ne:z≠j.map d'.one
  badEq:ZhuBadRankPack ZE (j.map d'.w) (j.map d'.lam) (j.map d'.P) (j.map d'.Q) (j.map d'.C)
    (j.map d'.NP) (j.map d'.one) (j.map d'.one) (j.map d'.F) (j.map d'.T)
  badStrict:ZhuBadRankPack ZE (j.map d'.w) (j.map d'.lam) (j.map d'.P) (j.map d'.Q) (j.map d'.C)
    (j.map d'.NP) (j.map d'.one) z (j.map d'.F) (j.map d'.T)

theorem zhu_joint_cert_forward (i:FullMap M E)(j:FullMap N E)
    (d:ZhuJointCertDeck M Z)(d':ZhuJointCertDeck N W)
    (bridge:ZhuJointCertBridge Z W ZE i j d d')
    {a r:M.Domain}{a':N.Domain}(align:i.map a=j.map a')
    (small:E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZE)) (j.map a') (j.map d'.w))
    (hit:ZhuJointCertDeck.Hit Z d r a):
    ∃s,j.map s=i.map r∧ZhuJointCertDeck.Hit W d' s a':=by
  have old:=zhu_global_cert_frame_image Z ZE i d.frame
  have new:=zhu_global_cert_frame_image W ZE j d'.frame
  have oldw:=image_fseq_l Z ZE i.map i.inj i.full d.hw
    (bridge.omega.symm▸bridge.real.1) d.words
  have neww:=image_fseq_l W ZE j.map j.inj j.full d'.hw bridge.real.1 d'.words
  have oldtr:=image_tree_l i.map i.inj i.full d.tree
  have hi:=zhu_global_cert_rank_image Z ZE i d.frame hit
  rw [bridge.omega] at old oldw hi
  rw [bridge.np,bridge.one,bridge.y,align] at hi
  have target:=zhu_global_cert_rank_push ZE bridge.real.1 old new bridge.lift oldw neww oldtr bridge.nodes hi
  exact zhu_global_counted_rank_forward ZE W j d'.frame d'.hw d'.np d'.ol d'.words d'.tree d'.yf
    bridge.real bridge.dc small bridge.zw bridge.ne bridge.badEq bridge.badStrict target

#print axioms zhu_joint_cert_forward
end UltimateL.RouteCol
