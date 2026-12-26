import ColumnZhuSignedFamily
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
/-- Any actual wellordered family of actual SCS sets, indexed by a
presented ordinal, has an actual SCS union. The single complete
positive A is used on both signs, with the SCS selection of paired
continuous reduction codes supplied by the original coding lemma. -/
theorem vp_presented_index_scs_union {w R θ κ A η H Q Y:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (card:M.IsInfiniteCardinal J w κ) (ar:M.MemberSubset A R) (ap:GhOrdinaryProjection Z w κ A)
    (cover:∀B,M.MemberSubset B R→(∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B)→
      Reduces (M:=M) w R B A∧GhOrdinaryProjection Z w κ B)
    (ord:M.IsOrdinal η) (norm:GhPresentedNorm Z w R θ η)
    (hf:M.IsSetFunctionFromTo J H η Q)
    (two:∀i B,Rd_entry_d i B H→GhTwoSuslin Z w R B)
    (union:∀x,M.mem x Y↔∃i B,Rd_entry_d i B H∧M.mem x B):
    GhTwoSuslin Z w R Y:=by
  obtain ⟨F,C,ff,onto,cp,read⟩:=norm
  obtain ⟨l,r,co,spl⟩:=gh_coordinates_split Z real
  have cmp:GhBinaryTest Z w R θ (GhRankLt (M:=M) η F):=by
    apply gh_pc_binary Z real ad dc th co
    refine ⟨C,cp,fun t tf=>?_⟩
    exact read t ((real.2 t).mpr (fn0_function_l K tf)) _
      ((real.2 _).mpr (fn0_function_l K (co.1.2.2 t tf))) _
      ((real.2 _).mpr (fn0_function_l K (co.2.1.2.2 t tf))) (spl t tf)
  have cov B br p: GhOrdinaryProjection Z w κ B:=(cover B br p).2
  obtain ⟨P,resp,ev⟩:=gh_pc_responses Z real ad dc th (gh_pc_unconditional_top Z real ad dc th)
  obtain ⟨O,op,safe,meet⟩:=zhu_signed_family_select Z real ad dc th resp
    (fun B br p=>(cover B br p).1) ord ff onto @cmp hf two
  let pos t x:=∃v,M.mem v R∧GhRun (M:=M) P (l (r t)) x v∧M.mem v A
  let neg t x:=∃v,M.mem v R∧GhRun (M:=M) P (r (r t)) x v∧M.mem v A
  have master:ZhuSuslinPC Z w R κ (fun x=>M.mem x A):=⟨A,ar,ap,fun _ _=>Iff.rfl⟩
  have eval {a b d:M.Domain→M.Domain} (_an:GhRealName (M:=M) w a) (bn:GhRealName (M:=M) w b)
      (dn:GhRealName (M:=M) w d):
      ZhuSuslinPC Z w R κ (fun t=>∃v,M.mem v R∧GhRun (M:=M) P (d t) (b t) v∧M.mem v A):=by
    apply zpc_ex Z real card co (body:=fun t v=>GhRun (M:=M) P (d t) (b t) v∧M.mem v A)
    exact zpc_and Z real card
      (zpc_from_pc Z real ad dc th cov (ev (gh_real_comp Z real dn co.1) (gh_real_comp Z real bn co.1) co.2.1))
      (zpc_subst Z real card co.2.1 master)
  have pn {a b:M.Domain→M.Domain} (an:GhRealName (M:=M) w a) (bn:GhRealName (M:=M) w b):
      ZhuSuslinPC Z w R κ (fun t=>pos (a t) (b t)):=
    eval an bn (gh_real_comp Z real co.1 (gh_real_comp Z real co.2.1 an))
  have nn {a b:M.Domain→M.Domain} (an:GhRealName (M:=M) w a) (bn:GhRealName (M:=M) w b):
      ZhuSuslinPC Z w R κ (fun t=>neg (a t) (b t)):=
    eval an bn (gh_real_comp Z real co.2.1 (gh_real_comp Z real co.2.1 an))
  have plus:=zpc_ex Z real card co (body:=fun x t=>M.mem t O∧pos t x)
    (zpc_and Z real card (zpc_from_pc Z real ad dc th cov (gh_pc_subst Z real ad dc th co.2.1 op)) (pn co.2.1 co.1))
  have minus:=zpc_all Z real ad dc th card cov co spl (body:=fun x t=>¬M.mem t O∨neg t x)
    (zpc_or Z real
      (zpc_from_pc Z real ad dc th cov (gh_pc_subst Z real ad dc th co.2.1 (gh_pc_not Z real ad dc th op)))
      (nn co.2.1 co.1))
  have row t u p c d B (tr:M.mem t R) (pr:M.mem p R) (ts:GhSplit Z w t u p) (ps:GhSplit Z w p c d)
      (sig:ZhuSignedRows R A P B c d) (x:M.Domain) (xr:M.mem x R):
      (pos t x↔M.mem x B)∧(neg t x↔¬M.mem x B):=by
    have tf:=fn0_of_function_l K ((real.2 t).mp tr)
    have pf:=fn0_of_function_l K ((real.2 p).mp pr)
    obtain ⟨_,eq⟩:=gh_split_eq Z real.1 (spl t tf) ts
    obtain ⟨ce,de⟩:=gh_split_eq Z real.1 (spl p pf) ps
    exact ⟨(show pos t x↔_ from by unfold pos; rw [eq,ce]; exact (sig x xr).1.symm),
      (show neg t x↔_ from by unfold neg; rw [eq,de]; exact (sig x xr).2.symm)⟩
  have yr:M.MemberSubset Y R:=fun x xy=>by
    obtain ⟨i,B,ib,xb⟩:=(union x).mp xy
    exact (two i B ib).1 x xb
  have pLaw x (xr:M.mem x R):(∃t,M.mem t R∧M.mem t O∧pos t x)↔M.mem x Y:=by
    constructor
    · rintro ⟨t,tr,to,tx⟩
      obtain ⟨_,u,_,p,pr,ts,c,_,d,_,ps,i,B,_,ib,sig⟩:=safe t to
      exact (union x).mpr ⟨i,B,ib,(row t u p c d B tr pr ts ps sig x xr).1.mp tx⟩
    · intro xy
      obtain ⟨i,B,ib,xb⟩:=(union x).mp xy
      obtain ⟨t,u,p,c,d,to,_,pr,ts,_,_,ps,sig⟩:=meet i B ib
      have tr:=(safe t to).1
      exact ⟨t,tr,to,(row t u p c d B tr pr ts ps sig x xr).1.mpr xb⟩
  have nLaw x (xr:M.mem x R):(∀t,M.mem t R→¬M.mem t O∨neg t x)↔¬M.mem x Y:=by
    constructor
    · intro neg xy
      obtain ⟨i,B,ib,xb⟩:=(union x).mp xy
      obtain ⟨t,u,p,c,d,to,_,pr,ts,_,_,ps,sig⟩:=meet i B ib
      have tr:=(safe t to).1
      exact (row t u p c d B tr pr ts ps sig x xr).2.mp ((neg t tr).resolve_left (fun no=>no to)) xb
    · intro no t tr
      by_cases to:M.mem t O
      · obtain ⟨_,u,_,p,pr,ts,c,_,d,_,ps,i,B,_,ib,sig⟩:=safe t to
        exact .inr ((row t u p c d B tr pr ts ps sig x xr).2.mpr (fun xb=>no ((union x).mpr ⟨i,B,ib,xb⟩)))
      · exact .inl to
  obtain ⟨V,vr,vp,vl⟩:=plus
  have ve:V=Y:=Z.1.eq_of_same_members _ _ fun x=>by
    by_cases xr:M.mem x R
    · exact (vl x (fn0_of_function_l K ((real.2 x).mp xr))).trans (pLaw x xr)
    · exact ⟨fun xv=>(xr (vr x xv)).elim,fun xy=>(xr (yr x xy)).elim⟩
  obtain ⟨D,dr,dp,dl⟩:=minus
  refine ⟨yr,D,κ,κ,?_,card.1.1,ve ▸ vp,card.1.1,dp⟩
  intro x
  constructor
  · intro xd
    have xr:=dr x xd
    exact ⟨xr,(nLaw x xr).mp ((dl x (fn0_of_function_l K ((real.2 x).mp xr))).mp xd)⟩
  · rintro ⟨xr,no⟩
    exact (dl x (fn0_of_function_l K ((real.2 x).mp xr))).mpr ((nLaw x xr).mpr no)

#print axioms vp_presented_index_scs_union
end UltimateL.RouteCol
