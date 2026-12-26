import ColumnZhuBadFrameUnique
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 6000000

include Z ZE in
/-- A genuine BAD rank pack for the original checked tree in one
generic extension gives the actual canonical BAD rank pack already
in the ground. All finite node laws are absolute and canonical;
the rank itself need not be the checked image of the outer rank.
This makes the same pack transportable by the evaluated tower map
and valid in every subsequent forcing extension. -/
theorem zhu_bad_pack_down {w Λ P Q C NP one full F T:M.Domain}
    (hw:M.IsOmega w)(ol:M.IsOrdinal Λ)
    (pp:M.IsCartesianProduct J P w Λ)(qp:M.IsCartesianProduct J Q w P)(cp:M.IsCartesianProduct J C w Q)
    (fs:Fseq_space_d J w C F)(tree:Tree_d F T)
    (p:ZhuBadRankPack ZE (j.map w) (j.map Λ) (j.map P) (j.map Q) (j.map C)
      (j.map NP) (j.map one) (j.map full) (j.map F) (j.map T)):
    Nonempty (ZhuBadRankPack Z w Λ P Q C NP one full F T):=by
  obtain ⟨r,d,cf⟩:=zhu_global_cert_frame Z pp qp cp
  obtain ⟨P0,G,H,A,Y,bs⟩:=zhu_bad_letter_space Z cp
  obtain ⟨lmap,rmap,fmap,gmap,mmap,bf⟩:=zhu_bad_letter_maps Z bs
  obtain ⟨W,ws⟩:=ZF.fseq_space_exists_l J Z hw Y
  obtain ⟨B,bt,br⟩:=zhu_bad_tree Z cf bf (NP:=NP) (one:=one) (full:=full) fs ws tree
  have cfE:=zhu_global_cert_frame_image Z ZE j cf
  have bfE:=zhu_bad_letter_frame_image Z ZE j bf
  have he:=image_omega_kp_l j.map j.inj j.full Z KE hw
  have wsE:=image_fseq_l Z ZE j.map j.inj j.full hw he ws
  obtain ⟨crE,cdE⟩:=zhu_global_cert_maps_unique ZE cfE p.certFrame
  obtain ⟨pE,gE,hE,aE,yE⟩:=zhu_bad_space_unique ZE bfE.space p.badFrame.space
  have other:ZhuBadLetterFrame ZE (j.map w) (j.map Q) (j.map C) (j.map P0) (j.map G) (j.map H)
      (j.map A) (j.map Y) p.lmap p.rmap p.fmap p.gmap p.mmap:=by
    rw [pE,gE,hE,aE,yE];exact p.badFrame
  obtain ⟨le,re,fe,ge,me⟩:=zhu_bad_maps_unique ZE bfE other
  have wE:j.map W=p.W:=ZE.1.eq_of_same_members _ _ fun v=>(wsE v).trans ((yE.symm▸p.words) v).symm
  have brE:=zhu_bad_tree_read_image Z ZE j cf bf ws br
  rw [le,re,fe,ge,me,crE,cdE,wE] at brE
  have bE:j.map B=p.B:=ZE.1.eq_of_same_members _ _ fun v=>(brE v).trans (p.read v).symm
  have no b (bf':M.IsSetFunctionFromTo J b w Y) (bt':Branch_d W B b):False:=by
    have fn:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full bf'
    have yes:Branch_d p.W p.B (j.map b):=wE▸bE▸(vp_literal_branch_image j).mp bt'
    exact Cg_rank_d.no_branch_l ZE he p.words p.tree p.rank (yE▸fn) yes
  obtain ⟨α,k,rk⟩:=zhu_bad_direct_rank Z cf bf hw ol ws bt no
  exact ⟨⟨r,d,P0,G,H,A,Y,lmap,rmap,fmap,gmap,mmap,W,B,α,k,cf,bf,ws,bt,br,rk⟩⟩

#print axioms zhu_bad_pack_down
end UltimateL.RouteCol
