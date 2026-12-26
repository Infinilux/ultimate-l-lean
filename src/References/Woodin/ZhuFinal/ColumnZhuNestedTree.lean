import ColumnZhuNestedTrackRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.Sealing.Measure
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4500000

include Z in
/-- Ordinary pointwise-packed triple Suslin tree and nested arithmetic
certificate tree have exactly the same actual projections. No Change
of ordinal alphabet beyond the displayed finite coordinate tracks. -/
theorem zhu_nested_tree_equiv {w Λ P Q C cr cd Y W T NP:M.Domain}
    (hw:M.IsOmega w)(cf:ZhuGlobalCertFrame Z w Λ P Q C cr cd)
    (yp:M.IsCartesianProduct J Y w Λ)(np:Npair_d J w NP)
    (ws:Fseq_space_d J w Y W)(tree:Tree_d W T):
    ∃e F U,M.IsSetBijectionFromTo J e C Y∧Fseq_space_d J w C F∧Tree_d F U∧
      ∀y r d s t,M.IsSetFunctionFromTo J y w w→M.IsSetFunctionFromTo J r w w→M.IsSetFunctionFromTo J d w w→
        M.IsSetFunctionFromTo J s w w→M.IsSetFunctionFromTo J t w w→Rp_d J NP r d s→Rp_d J NP y s t→
        (ZhuGlobalCertAt Z w C F U cr cd y r d↔Tp_projection_d J w w Y W T t):=by
  obtain ⟨e,eb,er⟩:=zhu_nested_encode Z cf yp np
  obtain ⟨F,fs⟩:=ZF.fseq_space_exists_l J Z hw C
  obtain ⟨U,pull⟩:=tr_pull_exists_l J Z e F T
  have ut:=pull.tree_l J Z eb.1.1 fs ws tree
  obtain ⟨g,gb,gr⟩:=ZF.exists_inverseBijectionWithPairs Z J eb
  refine ⟨e,F,U,eb,fs,ut,?_⟩
  intro y r d s t yf rf df sf tf inner outer
  constructor
  · rintro ⟨b,bf,bt,ypj,_,_,rr,dr⟩
    obtain ⟨q,qf,rc⟩:=ZF.fseq_compose_l J Z eb.1.1 bf
    exact ⟨q,qf,(pull.branch_l J Z hw eb.1.1 fs ws bf rc).mp bt,
      zhu_nested_track_read Z cf er bf qf rc ypj rr dr inner outer tf⟩
  · rintro ⟨q,qf,qt,tp⟩
    obtain ⟨b,bf,inv⟩:=ZF.fseq_compose_l J Z gb.1.1 qf
    have rc:Fseq_recode_d J e b q:=by
      refine ⟨qf.1.1,fun i v=>⟨?_,?_⟩⟩
      · intro iv
        obtain ⟨u,uc,vu⟩:=gb.1.1.2.2 v (qf.output_mem_of_pairMember iv)
        exact ⟨u,(inv.2 i u).mpr ⟨v,iv,vu⟩,(gr v u).mp vu⟩
      · rintro ⟨u,iu,uv⟩
        obtain ⟨v',iv',v'u⟩:=(inv.2 i u).mp iu
        exact eb.1.1.1.2 u v' v ((gr v' u).mp v'u) uv▸iv'
    have bu:=(pull.branch_l J Z hw eb.1.1 fs ws bf rc).mpr qt
    obtain ⟨l,lmap⟩:=tp_left_l J Z cf.pairC
    obtain ⟨y₀,y₀f,by₀⟩:=ZF.fseq_compose_l J Z lmap.1 bf
    obtain ⟨r₀,r₀f,br₀⟩:=ZF.fseq_compose_l J Z cf.rFn bf
    obtain ⟨d₀,d₀f,bd₀⟩:=ZF.fseq_compose_l J Z cf.dFn bf
    have byp: M.IsLeftFunctionProjection J y₀ b w w:=(lmap.projection_l J Z bf).mp by₀
    obtain ⟨s₀,s₀f,inn⟩:=rp_exists_l J Z np r₀f d₀f
    obtain ⟨t₀,t₀f,out⟩:=rp_exists_l J Z np y₀f s₀f
    have tp₀:=zhu_nested_track_read Z cf er bf qf rc byp br₀ bd₀ inn out t₀f
    have te:t₀=t:=by
      apply Z.1.eq_of_same_members
      intro a
      constructor
      · intro h
        obtain ⟨i,v,ap⟩:=t₀f.1.1 a h
        obtain ⟨q',qp,qt⟩:=(tp.2 i v).mpr ((tp₀.2 i v).mp ⟨a,ap,h⟩)
        exact J.unique qp ap▸qt
      · intro h
        obtain ⟨i,v,ap⟩:=tf.1.1 a h
        obtain ⟨q',qp,qt⟩:=(tp₀.2 i v).mpr ((tp.2 i v).mp ⟨a,ap,h⟩)
        exact J.unique qp ap▸qt
    subst t₀
    obtain ⟨rfl,rfl⟩:=rp_injective_l J Z.1 np y₀f s₀f yf sf out outer
    obtain ⟨rfl,rfl⟩:=rp_injective_l J Z.1 np r₀f d₀f rf df inn inner
    exact ⟨b,bf,bu,byp,rf,df,br₀,bd₀⟩

#print axioms zhu_nested_tree_equiv
end UltimateL.RouteCol
