import ColumnZhuInitialPayoff
import YesMetaZFC.SetTheory.Ord.OrderType
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

include Z in
theorem zhu_increasing_ordinal_bound {a b F:M.Domain}
    (oa:M.IsOrdinal a) (ob:M.IsOrdinal b)
    (fn:M.IsSetFunctionFromTo J F a b)
    (inc:∀ x y i j,Rd_entry_d x i F→Rd_entry_d y j F→M.mem x y→M.mem i j):
    (∀ x y,Rd_entry_d x y F→M.MemberSubset x y)∧M.MemberSubset a b := by
  obtainₛ Bad,law:=⟪x∈a | ∃ y∈b,rd_entry0_sat_l(x,y,F)∧¬x⊆y⟫
  have ok x y (xy:Rd_entry_d x y F):M.MemberSubset x y:=by
    apply Classical.byContradiction
    intro no
    obtain ⟨u,ub,min⟩:=KP.mem_minimal_exists_d K
      ⟨x,(law x).mpr ⟨fn.input_mem_of_pairMember xy,y,fn.output_mem_of_pairMember xy,xy,no⟩⟩
    obtain ⟨ua,v,vb,uv,nu⟩:=(law u).mp ub
    apply nu
    intro i iu
    have ia:=oa.transitive u ua i iu
    obtain ⟨j,jb,ij⟩:=fn.2.2 i ia
    have jv:=inc i u j v ij uv iu
    have le:M.MemberSubset i j:=Classical.byContradiction
      (fun no'=>min i ((law i).mpr ⟨ia,j,jb,ij,no'⟩) iu)
    exact ordinal_down_l K (oa.mem ia) (ob.mem vb) le jv
  exact ⟨ok,fun x xa=>by
    obtain ⟨y,yb,xy⟩:=fn.2.2 x xa
    exact ordinal_down_l K (oa.mem xa) ob (ok x y xy) yb⟩


include Z in
theorem zhu_initial_positive {w R θ A₀ T₀ κ A z f g o:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (sub0:M.MemberSubset A₀ R) (seed:Seed (M:=M) A₀ R T₀)
    (all:∀x,La_d T₀ x) (empty:∀x,¬M.mem x o) (ze:∀x,¬M.mem x z)
    (idx:Kc_index_d J w f g)
    (det:∀γ,M.mem γ θ→OrdinalPullbackDetAt Z w γ R)
    (wk:M.mem w κ) (kt:M.mem κ θ) (reg:M.IsRegularCardinal J κ)
    (sub:M.MemberSubset A κ)
    (nonmax:∀α Q,M.mem α κ→M.MemberSubset Q α→∃P,
      (∀a,M.mem a P→M.IsOrdinal a)∧∀x,M.mem x R→¬RelativeIncl (M:=M) R P Q x):
    ∃Y ρ,M.mem ρ θ∧GhOrdinaryProjection Z w ρ Y∧M.MemberSubset Y R∧
      ∀t x b,M.mem t R→M.mem x R→M.mem b R→GhSplit Z w t x b→
        (M.mem t Y↔ZhuInitialCode Z A w z f g x b):=by
  have ok:=reg.isCardinal.1
  have inf:M.IsInfiniteCardinal J w κ:=⟨reg.isCardinal,ZF.exists_inclusionInjection Z J (ok.transitive.memberSubset wk)⟩
  have lim:=ZF.infiniteCardinal_isLimitOrdinal Z J real.1 (ZF.omega_cardinal_l J Z real.1) inf
  obtainₛ Pow,pw:=⟪𝒫(κ)⟫
  obtainₛ (point) FS,sf,sr:=⟪i∈κ ↦ C∈Pow | ∀a,a∈C↔(a∈A∧a∈i)∨a=i⟫ using J
  case value =>
    intro i ik
    obtainₛ C,cr:=⟪a∈κ | (a∈A∧a∈i)∨a=i⟫
    have law a:M.mem a C↔(M.mem a A∧M.mem a i)∨a=i:=
      (cr a).trans ⟨fun h=>h.2,fun h=>⟨h.elim (fun h=>ok.transitive i ik a h.2) (fun eq=>eq.symm ▸ ik),h⟩⟩
    exact ⟨C,(pw C).mpr (fun a ac=>((cr a).mp ac).1),law,
      fun C' h=>Z.1.eq_of_same_members _ _ fun a=>(law a).trans (h a).symm⟩
  have packets i C (ic:Rd_entry_d i C FS):∃Q,ZhuPrefix A i Q∧ZhuMarkedPrefix C i Q:=by
    have ik:=sf.input_mem_of_pairMember ic
    have law:=((sr i C).mp ic).2
    obtainₛ Q,qr:=⟪a∈A | a∈i⟫
    refine ⟨Q,qr,ok.mem ik,(law i).mpr (.inr rfl),?_,?_⟩
    · intro a
      exact (qr a).trans ⟨fun ⟨aa,ai⟩=>⟨(law a).mpr (.inl ⟨aa,ai⟩),ai⟩,
        fun ⟨ac,ai⟩=>((law a).mp ac).elim (fun h=>h)
          (fun eq=>(KP.mem_irrefl_d K i (eq ▸ ai)).elim)⟩
    · intro a ac
      exact ((law a).mp ac).elim (fun h=>.inl h.2) .inr
  obtain ⟨FA,CA,af,ar⟩:=low_payoff_family Z (R:=R) sf zhuBoundedGoodForm zhu_bounded_good_closed
  obtainₛ Ran,rr:=⟪ranₛ(FA)⟫ using J
  obtainₛ Y,yr:=⟪⋃Ran⟫
  have union t:M.mem t Y↔∃i B,Rd_entry_d i B FA∧M.mem t B:=by
    constructor
    · intro h
      obtain ⟨B,bR,tb⟩:=(yr t).mp h
      obtain ⟨i,ib⟩:=(rr B).mp bR
      exact ⟨i,B,ib,tb⟩
    · rintro ⟨i,B,ib,tb⟩
      exact (yr t).mpr ⟨B,(rr B).mpr ⟨i,ib⟩,tb⟩
  -- The canonical menu theorem needs genuine nonempty rows. Keep only
  -- these indices and reindex the literal same rows by their order type.
  obtainₛ I,ir:=⟪i∈κ | ∃B,rd_entry0_sat_l(i,B,FA)∧∃t,t∈B⟫ using J
  have iSub:M.MemberSubset I κ:=fun i ii=>((ir i).mp ii).1
  obtain ⟨L,η,lr,wo,typ⟩:=ZF.exists_membershipWellOrderType_of_subsetOrdinal Z J ok iSub
  have oe:=typ.isOrdinal Z J wo
  obtain ⟨D,df,dr⟩:=typ
  have dg:M.IsSetFunctionFromTo J D I η:=⟨df.1,df.2.1,fun a ai=>by
    obtain ⟨i,di⟩:=(df.2.1 a).mp ai
    exact ⟨i,(dr i).mpr ⟨a,di⟩,di⟩⟩
  have bij:M.IsSetBijectionFromTo J D I η:=⟨⟨dg,df.isSetInjective Z J wo⟩,
    fun j je=>by obtain ⟨a,aj⟩:=(dr j).mp je;exact ⟨a,dg.input_mem_of_pairMember aj,aj⟩⟩
  obtain ⟨G,gb,gr⟩:=ZF.exists_inverseBijectionWithPairs Z J bij
  have gf:M.IsSetFunctionFromTo J G η κ:=Structure.IsSetFunctionFromTo.mono_target_l J gb.1.1 iSub
  have inc i j a b (ia:Rd_entry_d i a G)(jb:Rd_entry_d j b G)(ij:M.mem i j):M.mem a b:=
    ((lr a b).mp ((df.relation_iff_mem Z J wo ((gr i a).mp ia) ((gr j b).mp jb)).mpr ij)).2.2
  have eSub: M.MemberSubset η κ:=(zhu_increasing_ordinal_bound Z oe ok gf inc).2
  have et:M.mem η θ:=by
    rcases KP.ordinal_trichotomy_l K oe ok with eq|lt|gt
    · exact eq.symm ▸ kt
    · exact th.1.transitive κ kt η lt
    · exact (KP.mem_irrefl_d K κ (eSub κ gt)).elim
  obtain ⟨FS',sf',sread⟩:=ZF.exists_compositionFunction Z J gf sf
  obtain ⟨FA',af',aread⟩:=ZF.exists_compositionFunction Z J gf af
  have union' t:M.mem t Y↔∃i B,Rd_entry_d i B FA'∧M.mem t B:=by
    constructor
    · rintro ty
      obtain ⟨i,B,ib,tb⟩:=(union t).mp ty
      have ii:M.mem i I:=(ir i).mpr ⟨af.input_mem_of_pairMember ib,B,ib,t,tb⟩
      obtain ⟨j,jη,ji⟩:=gb.2 i ii
      exact ⟨j,B,(aread j B).mpr ⟨jη,i,ji,ib⟩,tb⟩
    · rintro ⟨j,B,jb,tb⟩
      obtain ⟨_,i,ji,ib⟩:=(aread j B).mp jb
      exact (union t).mpr ⟨i,B,ib,tb⟩
  have src j (je:M.mem j η):∃C B P,Rd_entry_d j C FS'∧Rd_entry_d j B FA'∧
      (∀a,M.mem a C→M.IsOrdinal a)∧(∀a,M.mem a P→M.IsOrdinal a)∧
      (¬∃c,M.mem c R∧∀x,M.mem x R→RelLe (M:=M) o c x→RelativeIncl (M:=M) R P C x)∧
      M.MemberSubset B R∧(∃t,M.mem t B)∧∃φ:Formula 1 2,φ.FreeClosed∧∀t,M.mem t R→
        (M.mem t B↔Formula.satisfies (⟨fun j=>[C,t].get j,fun _=>C⟩:Env M 2) (vpPay_m φ)):=by
    obtain ⟨i,ii,ji⟩:=gb.1.1.2.2 j je
    obtain ⟨ik,B,ib,t,tb⟩:=(ir i).mp ii
    obtain ⟨C,_,ic⟩:=sf.2.2 i ik
    obtain ⟨Q,pr,pk⟩:=packets i C ic
    obtain ⟨ν,vk,iv⟩:=lim.2.2 i ik
    have ss:M.MemberSubset C ν:=fun a ac=>(pk.2.2.2 a ac).elim
      (fun ai=>(ok.mem vk).transitive i iv a ai) (fun eq=>eq.symm ▸ iv)
    obtain ⟨P,po,no⟩:=nonmax ν C vk ss
    have row:=ar i C B ic ib
    refine ⟨C,B,P,(sread j C).mpr ⟨je,i,ji,ic⟩,(aread j B).mpr ⟨je,i,ji,ib⟩,
      fun a ac=>ok.mem (ok.transitive ν vk a (ss a ac)),po,?_,
      fun t tb=>((row t).mp tb).1,⟨t,tb⟩,zhuBoundedGoodForm,zhu_bounded_good_closed,?_⟩
    · rintro ⟨c,cr,h⟩
      exact no c cr (h c cr (rel_le_refl Z o c))
    · intro t tr
      exact (row t).trans (and_iff_right tr)
  obtain ⟨ρ,rt,tree⟩:=vp_nonmaximal_code_union_projection Z real ad dc th sub0 seed all et empty det sf' af' src union'
  refine ⟨Y,ρ,rt,tree,?_,?_⟩
  · intro t ty
    obtain ⟨i,B,ib,tb⟩:=(union t).mp ty
    obtain ⟨C,_,ic⟩:=sf.2.2 i (af.input_mem_of_pairMember ib)
    exact ((ar i C B ic ib t).mp tb).1
  · intro t x b tr xr br sp
    constructor
    · intro ty
      obtain ⟨i,B,ib,tb⟩:=(union t).mp ty
      obtain ⟨C,_,ic⟩:=sf.2.2 i (af.input_mem_of_pairMember ib)
      obtain ⟨Q,pr,pk⟩:=packets i C ic
      exact zhu_pred_code_prefix Z pr ((zhu_bounded_good_payoff Z real tr sp ze idx pk).mp ((ar i C B ic ib t).mp tb).2)
    · intro h
      obtain ⟨i,Q,ik,pr,hp⟩:=zhu_initial_code_bounded Z real.1 wk reg sub (fn0_of_function_l K ((real.2 _).mp xr)) h
      obtain ⟨C,_,ic⟩:=sf.2.2 i ik
      obtain ⟨Q',pr',pk⟩:=packets i C ic
      have eq:Q'=Q:=Z.1.eq_of_same_members _ _ fun a=>(pr' a).trans (pr a).symm
      obtain ⟨B,_,ib⟩:=af.2.2 i ik
      exact (union t).mpr ⟨i,B,ib,(ar i C B ic ib t).mpr ⟨tr,
        (zhu_bounded_good_payoff Z real tr sp ze idx pk).mpr (eq.symm ▸ hp)⟩⟩

#print axioms zhu_initial_positive
end UltimateL.RouteCol
