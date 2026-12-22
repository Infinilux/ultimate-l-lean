import UltimateL_PrelimMeasureChain
import UltimateL_NamedCover
import UltimateL_NamedDecode
namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.CaptureModel
universe u
variable {M : Structure.{u}} {ω μ U X R A s i Y T H f V ρ Γ b t B Q F L P : M.Domain}
    (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
local notation "ord(" R ")" => (fun x y => Rd_entry_d (M := M) x y R)

/-! # The measurable-stage argument for internally countable conditions

No standardness of omega is assumed. Re-hull *inside* the elementary
stage, then compose the two internal satisfaction equivalences. -/
include C in
theorem internal_rehull {E δ : M.Domain} {names : List M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (card : M.IsCardinal I δ)
    (base : InternalCond I .countable ω δ A R names B)
    (stage : InternalElem I ω A R X) (bx : M.MemberSubset B X)
    (ex : M.MemberSubset E X) (small : M.CardinalLessOrEqual I E ω) :
    ∃ H, InternalCond I .countable ω δ A R names H ∧ M.MemberSubset B H ∧
      M.MemberSubset E H ∧ M.MemberSubset H X := by
  obtain ⟨c,R₀,d,S,pred,sub,el⟩ := stage
  obtain ⟨J,un⟩ := KP.exists_unionOfTwo K B E
  have subJ : M.MemberSubset J X := fun x hj => ((un x).mp hj).elim (bx x) (ex x)
  have smallJ := small_pair_union (k := .countable) Z hw wδ card base.2.2 small un
  obtain ⟨H,u,v,hsub,jh,size,hel⟩ := selem_hull_l I C hw sub.target subJ smallJ
  have bh : M.MemberSubset B H := fun x xb => jh x ((un x).mpr (.inl xb))
  have ah : Ssub_d I c u A R₀ H v := by
    refine ⟨sub.source,hsub.target,fun x xh => sub.subset x (hsub.subset x xh),?_⟩
    intro x y
    rw [hsub.relation,sub.relation]
    exact ⟨fun ⟨a,b,_,_,h⟩ => ⟨a,b,h⟩,
      fun ⟨a,b,h⟩ => ⟨a,b,hsub.subset _ a,hsub.subset _ b,h⟩⟩
  obtain ⟨w,codes⟩ := scode_exists_l I Z hw
  refine ⟨H,⟨⟨c,R₀,u,v,pred,ah,?_⟩,fun x xn => bh x (base.2.1 x xn),size⟩,
    bh,fun x xe => jh x ((un x).mpr (.inr xe)),hsub.subset⟩
  apply (selem_decode_l I Z.1 ah codes).mpr
  intro a f ac ff
  exact ((selem_decode_l I Z.1 sub codes).mp el a f ac
    (ff.mono_target_l I hsub.subset)).trans ((selem_decode_l I Z.1 hsub codes).mp hel a f ac ff)

theorem Measure.internal_grow {β : M.Domain} (meas : Measure M μ U)
    (hw : M.IsOmega ω) (wμ : M.mem ω μ)
    (lt : M.mem ρ μ) (rank : V_d I ρ V)
    (high : V_d I Γ A) (lim : M.IsLimitOrdinal Γ)
    (limβ : M.IsLimitOrdinal β) (sum : M.IsOrdinalAddition I Γ β ω)
    (rel : M.IsSetRelationOn I R A) (wo : M.IsSetCodedWellOrder I R A)
    (vt : M.MemberSubset V T)
    (hx : InternalCond I .full ω μ A R [μ,U,T] X) :
    ∃ H, InternalCond I .full ω μ A R [μ,U,T] H ∧ Jump (M := M) μ V X H := by
  have tr := v_transitive_l I high
  have ex := hx.1.external I Z hw tr
  have tx := hx.2.1 T (by simp)
  have mx := hx.2.1 μ (by simp)
  have card := (meas.measurable C hw wμ).1
  obtain ⟨s,sm,bd,safe⟩ := meas.point C hw wμ tr ex (hx.2.1 U (by simp))
    hx.2.2 lt rank (fun x xv => tr T (ex.1 _ tx) x (vt _ xv))
  have wa := tr _ (ex.1 _ mx) _ wμ
  have win := limit_windows Z high
    (omega_cofinal_internal I Z hw tr ex (Sub.refl M A) (.inl rfl) limβ sum high)
  obtain ⟨L,D,H,sg,un,dcl,xh,sh,cond⟩ := internal_singleton_hull C hw wa wμ card
    high lim rel wo hx mx sm win
  refine ⟨H,cond,xh,?_,s,sm,sh,bd⟩
  intro i iv ih
  obtain ⟨f,df,fn,si⟩ := singleton_graph Z high lim ex mx tx sm (vt _ iv)
    un sg ((dcl i).mp ih)
  exact safe f (mem_of_definable ex df) fn i iv si

local notation "IStage" => InternalCond I Kind.full ω μ A R [μ,U,T]

theorem internal_hit {δ S β : M.Domain} {names : List M.Domain}
    (meas : Measure M μ U)
    (hw : M.IsOmega ω) (wμ : M.mem ω μ)
    (lt : M.mem ρ μ) (rank : V_d I ρ V)
    (high : V_d I Γ A) (lim : M.IsLimitOrdinal Γ)
    (limβ : M.IsLimitOrdinal β) (sum : M.IsOrdinalAddition I Γ β ω)
    (rel : M.IsSetRelationOn I R A) (wo : M.IsSetCodedWellOrder I R A)
    (vt : M.MemberSubset V T)
    (wδ : M.mem ω δ) (d : M.IsCardinal I δ)
    (base : InternalCond I .countable ω δ A R names B)
    (mb : M.mem μ B) (ub : M.mem U B) (tb : M.mem T B)
    (st : Oc_stationary_d μ S) (cf : ∀ i, M.mem i S → M.IsCofinality I ω i) :
    ∃ H i, InternalCond I .countable ω δ A R names H ∧ Progress M B V H ∧
      M.mem i S ∧ UltimateL.Seed.TraceUnion (D := M) H μ i := by
  have full : IStage B := by
    refine ⟨base.1,?_,strict_of_bound Z (meas.measurable C hw wμ).1 wμ base.2.2⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  obtain ⟨P,L,ch,strict⟩ := chain_by_growth C meas hw wμ high full V
    (fun _ hx => meas.internal_grow C hw wμ lt rank high lim limβ sum rel wo vt hx)
  obtain ⟨i,X,E,si,ix,ex,small,tr⟩ := ch.internal_stationary C hw wμ
    ((meas.measurable C hw wμ).regular_l I Z) st cf
  have bx := (ch.stages i X ix).2
  obtain ⟨H,hh,bh,eh,hx⟩ := internal_rehull C hw wδ d base
    (strict i X ix).1 bx.extendsBase ex small
  exact ⟨H,i,hh,⟨bh,fun z zv zh => bx.agrees z zv (hx z zh)⟩,si,tr H eh hx⟩

end UltimateL.MeasureStep

namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.CaptureModel
universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {a : Parameters M}
    {x X Y d ρ η μ V B H P W R : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
variable (data : a.Data (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
    (sc : Intro.SupercompactAt (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) a.delta)

include data sc in
theorem internal_prepare (up : a.Upper I W P R)
    (xp : M.mem X P) (rd : M.mem ρ a.delta) (ex : M.mem η X) (ed : M.mem η a.delta) :
    ∃ Y μ U, M.mem Y P ∧ EndExt M a.delta (V_d I) Y X ∧ M.mem μ Y ∧ M.mem U Y ∧
      M.mem μ a.delta ∧ M.mem ρ μ ∧ M.mem η μ ∧ M.mem a.omega μ ∧ Measure M μ U := by
  have hw := data.towerData.omega
  have dt := delta_theta C data
  have rt := data.thetaRegular.isCardinal.1.transitive _ dt _ rd
  obtain ⟨Y,yp,yx,s,sy,ss,rs⟩ := lemma_2_12_internal C data (inaccessible C sc).2.1 up
    (ZF.v_ordinal_mem_l I Z data.middleRank rt) xp
  have hy : a.HighCond I Y := up.sound Z yp
  have dy := hy.2.1 a.delta (by simp [Parameters.highNames])
  obtain ⟨d,dy',dd,bd⟩ := bound_in_model Z hy.1 (v_transitive_l I data.highRank) data.regular
    data.regular.isLimitOrdinal data.above dy sy ((data.measureData.space s).mp ss).2
  have wy := omega_named Z data.highRank hw
    (v_transitive_l I data.highRank _ (hy.1.1 _ dy) _ data.above) hy.1
  obtain ⟨b,by',bd',below⟩ := bound_two C data dy' (yx.1 _ ex) dd ed
  obtain ⟨t,ty,td,upper⟩ := bound_two C data by' wy bd' data.above
  have lim := (add_omega_limit I Z hw data.thetaRegular.isCardinal.1 data.highSum).2
  obtain ⟨μ,U,my,uy,md,tm,h⟩ := old_measure Z (rank_window Z data.highRank lim) hy.1 ty dy
    (higher C sc dt data.thetaRegular.isLimitOrdinal td)
  obtain ⟨bm,wm⟩ := upper μ md tm
  obtain ⟨dm,em⟩ := below μ md bm
  exact ⟨Y,μ,U,yp,yx,my,uy,md,h.ord.transitive _ dm _ (bd ρ rs rd),em,wm,h⟩

include data sc in
/-- The countable branch of Claim 2.17.2: construction of the extension in
the dense labelling set, for arbitrary ground x and an old cover of it. -/
theorem internal_can_label (up : a.Upper I W P R) (count : a.kind = .countable) :
    UltimateL.Seed.NamedCanLabel a I P := by
  intro x X _ xp cv
  have hx : a.HighCond I X := up.sound Z xp
  have hw := data.towerData.omega
  have ord := data.regular.isCardinal.1
  obtain ⟨ρ,cut⟩ := cut_exists K a.delta X
  have rd := hx.2.2.cut_mem Z data.regular data.above cut
  obtain ⟨V,rv⟩ := ZF.v_exists_l I Z (ord.mem rd)
  obtain ⟨s,η,f,i,st,ex,fx,enum,ie,edge⟩ := old_enumeration C data hx cv
  obtain ⟨Y,μ,U,yp,yx,my,uy,md,rm,em,wm,meas⟩ :=
    internal_prepare C data sc up xp rd ex enum.2.1
  have hy : a.HighCond I Y := up.sound Z yp
  have dt := delta_theta C data
  have tr := v_transitive_l I data.middleRank
  have mt := tr _ (ZF.v_ordinal_mem_l I Z data.middleRank dt) _ md
  have tm := theta_mem C data hy
  have wy := omega_named Z data.highRank hw
    (v_transitive_l I data.highRank _ (hy.1.1 _ my) _ wm) hy.1
  obtain ⟨L,hL⟩ := make_split Z C (rank_window Z data.middleRank data.thetaRegular.isLimitOrdinal)
    hw wm mt em ((meas.measurable C hw wm).regular_l I Z)
  obtain ⟨S,sy,slice⟩ :=
    old_split Z data.highRank up.limit hy.1 tm wy my (yx.1 _ ex) hL
  obtain ⟨B,ib,station,cf⟩ := slice.2.1 i ie
  have vt := tr _ (ZF.v_mem_l I Z rv data.middleRank (data.thetaRegular.isCardinal.1.transitive
    _ dt _ rd))
  have y := (up.carrier Y).mp yp
  rw [count] at y
  obtain ⟨H,u,high,progress,ub,trace⟩ :=
    internal_hit C meas hw wm rm rv data.highRank up.limit data.thetaRegular.isLimitOrdinal
      data.highSum up.coded up.well vt data.above data.regular.isCardinal y my uy tm
      station (fun a ha => (cof_true Z hw a).mp (cf a ha))
  have hH : M.mem H P := (up.carrier H).mpr (by rw [count]; exact high)
  have endext : EndExt M a.delta (V_d I) H X := by
    refine ⟨fun z zx => progress.extendsBase _ (yx.1 _ zx),?_⟩
    intro z low zh
    exact yx.2 _ low (progress.agrees _ ((cut.low_iff Z ord rv z).mp low) zh)
  have et := tr _ mt _ em
  have bt := (entry_inside tr slice.1 ib).2
  have un : UltimateL.Seed.UniqueSlice (D := M) S := by
    rintro t j k ⟨b,jb,tb⟩ ⟨d,kd,td⟩
    exact slice.2.2 _ _ _ _ jb kd _ tb td
  exact ⟨H,hH,endext,μ,progress.extendsBase _ my,md,S,progress.extendsBase _ sy,slice.1,
    f,progress.extendsBase _ (yx.1 _ fx),enum.1,η,et,s,st,u,tr _ bt _ ub,i,tr _ et _ ie,
    B,bt,un,fn0_of_function_l K enum.2.2.1.1,trace,ib,ub,edge⟩

end UltimateL.MeasureStep
