import ColumnZhuBadLocalPack
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

set_predicate ZhuGlobalFrameRead / zhuGlobalFrameRead_m (w Λ P Q C cr cd) in M using Z,J,Z.1 :=
  ⟪Formula.satisfies_isCartesianProduct_iff(P,w,Λ)∧
    Formula.satisfies_isCartesianProduct_iff(Q,w,P)∧Formula.satisfies_isCartesianProduct_iff(C,w,Q)∧
    Formula.satisfies_isFunctionFromTo_iff(cr,C,w)∧Formula.satisfies_isFunctionFromTo_iff(cd,C,w)∧
    (∀v r,rd_entry0_sat_l(v,r,cr)↔v∈C∧ZhuGlobalCertR(v,r))∧
    (∀v d,rd_entry0_sat_l(v,d,cd)↔v∈C∧ZhuGlobalCertD(v,d))⟫

theorem zhu_global_frame_read {w Λ P Q C cr cd:M.Domain}:
    ZhuGlobalFrameRead Z w Λ P Q C cr cd↔ZhuGlobalCertFrame Z w Λ P Q C cr cd:=by
  constructor
  · rintro ⟨pp,qp,cp,rf,df,rr,dr⟩
    exact ⟨pp,qp,cp,rf,df,rr,dr⟩
  · intro f
    exact ⟨f.pairP,f.pairQ,f.pairC,f.rFn,f.dFn,f.rRead,f.dRead⟩

set_predicate ZhuBadLetterFrameRead / zhuBadLetterFrameRead_m (w Q C P G H A Y lmap rmap fmap gmap mmap) in M using Z,J,Z.1 :=
  ⟪Formula.satisfies_isCartesianProduct_iff(C,w,Q)∧
    Formula.satisfies_isCartesianProduct_iff(P,Q,Q)∧Formula.satisfies_isCartesianProduct_iff(G,w,w)∧
    Formula.satisfies_isCartesianProduct_iff(H,w,G)∧Formula.satisfies_isCartesianProduct_iff(A,P,H)∧
    Formula.satisfies_isCartesianProduct_iff(Y,w,A)∧
    Formula.satisfies_isFunctionFromTo_iff(lmap,Y,C)∧Formula.satisfies_isFunctionFromTo_iff(rmap,Y,C)∧
    Formula.satisfies_isFunctionFromTo_iff(fmap,Y,w)∧Formula.satisfies_isFunctionFromTo_iff(gmap,Y,w)∧
    Formula.satisfies_isFunctionFromTo_iff(mmap,Y,w)∧
    ∀v a b f g m,v∈Y→((rd_entry0_sat_l(v,a,lmap)∧rd_entry0_sat_l(v,b,rmap)∧
      rd_entry0_sat_l(v,f,fmap)∧rd_entry0_sat_l(v,g,gmap)∧rd_entry0_sat_l(v,m,mmap))↔ZhuBadLetterRead(v,a,b,f,g,m))⟫

theorem zhu_bad_letter_frame_read {w Q C P G H A Y lmap rmap fmap gmap mmap:M.Domain}:
    ZhuBadLetterFrameRead Z w Q C P G H A Y lmap rmap fmap gmap mmap↔
      ZhuBadLetterFrame Z w Q C P G H A Y lmap rmap fmap gmap mmap:=by
  constructor
  · rintro ⟨cp,pp,gp,hp,ap,yp,lf,rf,ff,gf,mf,read⟩
    exact ⟨⟨cp,pp,gp,hp,ap,yp⟩,lf,rf,ff,gf,mf,read⟩
  · intro f
    exact ⟨f.space.source,f.space.payload,f.space.gm,f.space.fgm,f.space.alphabetAux,f.space.alphabet,
      f.lFn,f.rFn,f.fFn,f.gFn,f.mFn,f.read⟩

set_predicate ZhuBadPackCore / zhuBadPackCore_m (w NP one full Y lmap rmap fmap gmap mmap cr cd W T B α k) in M using Z,J,Z.1,K :=
  ⟪Fseq_space_d(w,Y,W)∧Tree_d(W,B)∧
    (∀v,v∈B↔v∈W∧ZhuBadNode(w,NP,one,full,lmap,rmap,fmap,gmap,mmap,cr,cd,T,v))∧
    cg_rank0_sat_l(w,Y,B,α,k)⟫

set_predicate ZhuBadPackExists / zhuBadPackExists_m (w Λ P Q C NP one full T) in M using Z,J,Z.1,K :=
  ⟪∃cr cd P0 G H A Y lmap rmap fmap gmap mmap W B α k,
    ZhuGlobalFrameRead(w,Λ,P,Q,C,cr,cd)∧ZhuBadLetterFrameRead(w,Q,C,P0,G,H,A,Y,lmap,rmap,fmap,gmap,mmap)∧
    ZhuBadPackCore(w,NP,one,full,Y,lmap,rmap,fmap,gmap,mmap,cr,cd,W,T,B,α,k)⟫

theorem zhu_bad_pack_exists_read {w Λ P Q C NP one full F T:M.Domain}:
    ZhuBadPackExists Z w Λ P Q C NP one full T↔Nonempty (ZhuBadRankPack Z w Λ P Q C NP one full F T):=by
  constructor
  · rintro ⟨cr,cd,P0,G,H,A,Y,lmap,rmap,fmap,gmap,mmap,W,B,α,k,cf,bf,ws,tree,read,rk⟩
    exact ⟨⟨cr,cd,P0,G,H,A,Y,lmap,rmap,fmap,gmap,mmap,W,B,α,k,
      (zhu_global_frame_read Z).mp cf,(zhu_bad_letter_frame_read Z).mp bf,ws,tree,read,rk⟩⟩
  · rintro ⟨p⟩
    exact ⟨p.cr,p.cd,p.P0,p.G,p.H,p.A,p.Y,p.lmap,p.rmap,p.fmap,p.gmap,p.mmap,p.W,p.B,p.α,p.k,
      (zhu_global_frame_read Z).mpr p.certFrame,(zhu_bad_letter_frame_read Z).mpr p.badFrame,p.words,p.tree,p.read,p.rank⟩

noncomputable def zhuBadPackFormula:Formula 1 9:=
  zhuBadPackExists_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
theorem zhuBadPackFormula_closed:zhuBadPackFormula.FreeClosed:=
  zhuBadPackExists_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl

include Z in
theorem zhuBadPackFormula_read (ρ:Env M 9)(F:M.Domain):
    Formula.satisfies ρ zhuBadPackFormula↔Nonempty (ZhuBadRankPack Z
      (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) F (ρ.bound 8)):=by
  have h:Formula.satisfies ρ zhuBadPackFormula↔ZhuBadPackExists Z
    (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8):=by
    simp only [zhuBadPackFormula,zhuBadPackExists_sat_l Z]
    rfl
  exact h.trans (zhu_bad_pack_exists_read Z)

#print axioms zhu_bad_pack_exists_read
#print axioms zhuBadPackFormula_read
end UltimateL.RouteCol
