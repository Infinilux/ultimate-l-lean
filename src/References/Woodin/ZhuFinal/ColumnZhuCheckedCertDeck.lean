import ColumnZhuClassDeckLaw
import ColumnZhuBadPackDown
import ColumnZhuRelativeOrderOuter
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4500000

/-- All invariant certificate parameters, and both actual ground
BAD rank certificates. The generic real is deliberately NOT a
field. This is the deck needed by evaluated-hull stationarity. -/
structure ZhuCheckedCertDeck (w U z:M.Domain) where
  lam:M.Domain
  P:M.Domain
  Q:M.Domain
  C:M.Domain
  F:M.Domain
  T:M.Domain
  NP:M.Domain
  one:M.Domain
  cr:M.Domain
  cd:M.Domain
  decode:ZhuDeckDecode Z U w lam P Q C F T NP one cr cd
  hw:M.IsOmega w
  ol:M.IsOrdinal lam
  np:Npair_d J w NP
  frame:ZhuGlobalCertFrame Z w lam P Q C cr cd
  words:Fseq_space_d J w C F
  tree:Tree_d F T
  zw:M.mem z w
  oneMem:M.mem one w
  ne:z≠one
  badEq:ZhuBadRankPack Z w lam P Q C NP one one F T
  badStrict:ZhuBadRankPack Z w lam P Q C NP one z F T

noncomputable def ZhuCheckedCertDeck.image {w U z:M.Domain}(e:FullMap M E)
    (d:ZhuCheckedCertDeck Z w U z){r:E.Domain}
    (rr:E.IsSetFunctionFromTo JE r (e.map w) (e.map w)):ZhuJointCertDeck E ZE:=
  ⟨e.map w,e.map d.lam,e.map d.P,e.map d.Q,e.map d.C,e.map d.cr,e.map d.cd,e.map d.F,e.map d.T,
    e.map d.NP,e.map d.one,r,image_omega_kp_l e.map e.inj e.full Z KE d.hw,
    (KP.kp_ord_image_l K KE e.map e.inj e.full).mp d.ol,zhu_npair_image Z ZE e d.np,
    zhu_global_cert_frame_image Z ZE e d.frame,
    image_fseq_l Z ZE e.map e.inj e.full d.hw (image_omega_kp_l e.map e.inj e.full Z KE d.hw) d.words,
    image_tree_l e.map e.inj e.full d.tree,rr⟩

include Z ZE in
theorem zhu_checked_cert_down {w U z Λ P Q C F T NP one cr cd:M.Domain}(e:FullMap M E)
    (dec:ZhuDeckDecode Z U w Λ P Q C F T NP one cr cd)
    (law:ZhuBasicDeckLaw ZE (e.map w) (e.map F) (e.map T) (e.map NP) (e.map one))
    (ze:∀a,¬M.mem a z)(zw:M.mem z w)
    (badEq:ZhuBadRankPack ZE (e.map w) (e.map Λ) (e.map P) (e.map Q) (e.map C)
      (e.map NP) (e.map one) (e.map one) (e.map F) (e.map T))
    (badStrict:ZhuBadRankPack ZE (e.map w) (e.map Λ) (e.map P) (e.map Q) (e.map C)
      (e.map NP) (e.map one) (e.map z) (e.map F) (e.map T)):
    ∃d:ZhuCheckedCertDeck Z w U z,
      d.lam=Λ∧d.P=P∧d.Q=Q∧d.C=C∧d.F=F∧d.T=T∧d.NP=NP∧d.one=one∧d.cr=cr∧d.cd=cd:=by
  obtain ⟨U₀,B,rows,hw,ol,pp,qp,cp,fs,tr,nr,maps⟩:=dec
  obtain ⟨rf,df,rr,dr⟩:=maps
  have frame:ZhuGlobalCertFrame Z w Λ P Q C cr cd:=⟨pp,qp,cp,fn0_function_l K rf,fn0_function_l K df,rr,dr⟩
  have np:=vp_npair_reflect Z ZE e law.1
  have tree:Tree_d F T:=(vp_tree_image_iff e).mpr law.2.1
  have ne:z≠one:=by
    intro eq
    obtain ⟨u,uo⟩:=law.2.2.2
    obtain ⟨u₀,uu,_⟩:=(e.full z u).mp (eq.symm▸uo)
    exact ze u₀ uu
  obtain ⟨p⟩:=zhu_bad_pack_down Z ZE e hw ol pp qp cp fs tree badEq
  obtain ⟨q⟩:=zhu_bad_pack_down Z ZE e hw ol pp qp cp fs tree badStrict
  exact ⟨⟨Λ,P,Q,C,F,T,NP,one,cr,cd,⟨U₀,B,rows,hw,ol,pp,qp,cp,fs,tr,nr,rf,df,rr,dr⟩,
    hw,ol,np,frame,fs,tree,zw,e.mem.mp law.2.2.1,ne,p,q⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms ZhuCheckedCertDeck.image
#print axioms zhu_checked_cert_down
end UltimateL.RouteCol
