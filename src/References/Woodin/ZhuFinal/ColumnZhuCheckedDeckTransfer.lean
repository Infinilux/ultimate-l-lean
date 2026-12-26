import ColumnZhuCheckedCertUnique
import ColumnZhuDeckDecodeImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M N E:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(ZE:E.Models ZF)
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 7500000

structure ZhuCheckedCertAlignment (i:FullMap M E)(j:FullMap N E)
    {w U z:M.Domain}{w' U' z':N.Domain}
    (d:ZhuCheckedCertDeck Z w U z)(d':ZhuCheckedCertDeck W w' U' z'):Prop where
  w:i.map w=j.map w'
  lam:i.map d.lam=j.map d'.lam
  P:i.map d.P=j.map d'.P
  Q:i.map d.Q=j.map d'.Q
  C:i.map d.C=j.map d'.C
  F:i.map d.F=j.map d'.F
  T:i.map d.T=j.map d'.T
  NP:i.map d.NP=j.map d'.NP
  one:i.map d.one=j.map d'.one
  cr:i.map d.cr=j.map d'.cr
  cd:i.map d.cd=j.map d'.cd

theorem zhu_checked_images_align (i:FullMap M E)(j:FullMap N E)
    {w U z:M.Domain}{w' U' z':N.Domain}(d:ZhuCheckedCertDeck Z w U z)(d':ZhuCheckedCertDeck W w' U' z')
    (a:ZhuCheckedCertAlignment Z W i j d d'){r:E.Domain}
    (rr:E.IsSetFunctionFromTo JE r (i.map w) (i.map w))
    (rr':E.IsSetFunctionFromTo JE r (j.map w') (j.map w')):
    d.image Z ZE i rr=d'.image W ZE j rr':=by
  have h0:=a.w
  have h1:=a.lam
  have h2:=a.P
  have h3:=a.Q
  have h4:=a.C
  have h5:=a.F
  have h6:=a.T
  have h7:=a.NP
  have h8:=a.one
  have h9:=a.cr
  have h10:=a.cd
  unfold ZhuCheckedCertDeck.image
  congr

include Z W ZE in
/-- Transport the actual ground certificate deck including BAD
rank supplies to ANY true same-ordinal ground containing the
literal invariant code. This is not an assumption that the whole
old relative model or the old successful realset is present. -/
theorem zhu_checked_deck_transfer (i:FullMap M E)(j:FullMap N E)
    {w U z:M.Domain}{w' U' z':N.Domain}(d:ZhuCheckedCertDeck Z w U z)
    (io:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧i.map a₀=a)
    (jo:∀a,E.IsOrdinal a→∃a₀,N.IsOrdinal a₀∧j.map a₀=a)
    (uw:i.map U=j.map U')(ww:i.map w=j.map w')(zz:i.map z=j.map z')
    (zempty:∀a,¬N.mem a z'):
    ∃d':ZhuCheckedCertDeck W w' U' z',ZhuCheckedCertAlignment Z W i j d d':=by
  have idec:=zhu_deck_decode_image Z ZE i io d.decode
  rw [uw] at idec
  obtain ⟨s,sv,dec⟩:=zhu_deck_decode_down W ZE j jo idec
  have sw:s 0=w':=j.inj ((sv 0).trans ww)
  have dec0:ZhuDeckDecode W U' w' (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10):=sw▸dec
  have zw':N.mem z' w':=j.mem.mp (zz▸ww▸i.mem.mpr d.zw)
  have nonempty:E.mem (i.map z) (i.map d.one)∨∃a,E.mem a (i.map d.one):=by
    have h:∃a,M.mem a d.one:=Classical.byContradiction fun no=>
      d.ne (Z.1.eq_of_same_members _ _ fun a=>⟨fun az=>by
        -- z is the actual empty marker, as also determined by the target.
        exact (zempty ((j.full z' (i.map a)).mp (zz▸i.mem.mpr az)).choose
          ((j.full z' (i.map a)).mp (zz▸i.mem.mpr az)).choose_spec.1).elim,
        fun ao=>(no ⟨a,ao⟩).elim⟩)
    obtain ⟨a,ao⟩:=h
    exact .inr ⟨i.map a,i.mem.mpr ao⟩
  have law:ZhuBasicDeckLaw ZE (i.map w) (i.map d.F) (i.map d.T) (i.map d.NP) (i.map d.one):=
    ⟨zhu_npair_image Z ZE i d.np,image_tree_l i.map i.inj i.full d.tree,i.mem.mpr d.oneMem,
      nonempty.elim (fun h=>⟨i.map z,h⟩) id⟩
  have law0:ZhuBasicDeckLaw ZE (j.map w') (j.map (s 5)) (j.map (s 6)) (j.map (s 7)) (j.map (s 8)):=by
    rw [←ww,sv 5,sv 6,sv 7,sv 8];exact law
  have eq0:ZhuBadRankPack ZE (j.map w') (j.map (s 1)) (j.map (s 2)) (j.map (s 3)) (j.map (s 4)) (j.map (s 7))
      (j.map (s 8)) (j.map (s 8)) (j.map (s 5)) (j.map (s 6)):=by
    rw [←ww,sv 1,sv 2,sv 3,sv 4,sv 7,sv 8,sv 5,sv 6]
    exact zhu_bad_rank_pack_image Z ZE i d.hw d.badEq
  have st0:ZhuBadRankPack ZE (j.map w') (j.map (s 1)) (j.map (s 2)) (j.map (s 3)) (j.map (s 4)) (j.map (s 7))
      (j.map (s 8)) (j.map z') (j.map (s 5)) (j.map (s 6)):=by
    rw [←ww,sv 1,sv 2,sv 3,sv 4,sv 7,sv 8,sv 5,sv 6,←zz]
    exact zhu_bad_rank_pack_image Z ZE i d.hw d.badStrict
  obtain ⟨d',e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩:=zhu_checked_cert_down W ZE j dec0 law0 zempty zw' eq0 st0
  exact ⟨d',ww,(sv 1).symm.trans (congrArg j.map e1.symm),(sv 2).symm.trans (congrArg j.map e2.symm),
    (sv 3).symm.trans (congrArg j.map e3.symm),(sv 4).symm.trans (congrArg j.map e4.symm),
    (sv 5).symm.trans (congrArg j.map e5.symm),(sv 6).symm.trans (congrArg j.map e6.symm),
    (sv 7).symm.trans (congrArg j.map e7.symm),(sv 8).symm.trans (congrArg j.map e8.symm),
    (sv 9).symm.trans (congrArg j.map e9.symm),(sv 10).symm.trans (congrArg j.map e10.symm)⟩

#print axioms zhu_checked_images_align
#print axioms zhu_checked_deck_transfer
end UltimateL.RouteCol
