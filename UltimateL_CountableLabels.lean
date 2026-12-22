import UltimateL_HigherMeasure
import UltimateL_SliceWindow
import UltimateL_MeasureList
import UltimateL_CanonicalCover

/-!
# Countable tower: constructing ground labels

The enumeration is chosen in the first condition; its index for x
need not be there. The higher measure and the stationary slices are
chosen in a second condition. The final hull agrees at the original
cut, and is not required to end extend that second condition.
-/
namespace UltimateL.MeasureStep
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal
open UltimateL.Prelim UltimateL.CoveringInternal UltimateL.CaptureModel
universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {a : Parameters M}
    {x X Y d ρ η μ V B H : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "K" => ZF.modelsKP (ZFC.models_zf_l C)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
variable (data : a.Data (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))))
    (sc : Intro.SupercompactAt (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) a.delta)

include data in
theorem delta_theta : M.mem a.delta a.theta :=
  data.thetaRegular.isCardinal.1.transitive _ data.thetaAbove _ (data.toRankData.delta_low Z)

include data in
theorem bound_two {p q : M.Domain} (px : M.mem p X) (qx : M.mem q X)
    (pd : M.mem p a.delta) (qd : M.mem q a.delta) :
    ∃ b, M.mem b X ∧ M.mem b a.delta ∧ ∀ μ, M.mem μ a.delta → M.mem b μ → M.mem p μ ∧ M.mem q μ := by
  have ord := data.regular.isCardinal.1
  rcases KP.ordinal_trichotomy_l K (ord.mem pd) (ord.mem qd) with e|lt|gt
  · exact ⟨p,px,pd,fun _ _ h => ⟨h,e ▸ h⟩⟩
  · exact ⟨q,qx,qd,fun _ md h => ⟨(ord.mem md).transitive _ h _ lt,h⟩⟩
  · exact ⟨p,px,pd,fun _ md h => ⟨h,(ord.mem md).transitive _ h _ gt⟩⟩

include data in
theorem old_enumeration (hx : a.HighCond I X) (cv : Covers M a.smallPower x X) :
    ∃ s η f i, M.mem s a.thetaRank ∧ M.mem η X ∧ M.mem f X ∧ Lists I a.thetaRank a.delta s η f ∧
      M.mem i η ∧ Rd_entry_d i x f := by
  obtain ⟨s,sx,ss,xs⟩ := cv
  obtain ⟨sub,small⟩ := (data.measureData.space s).mp ss
  have dt := delta_theta C data
  have st := (UltimateL.Seed.small_in_rank Z data.thetaRegular data.regular.isCardinal
    dt data.middleRank sub small).1
  obtain ⟨η,f,h⟩ := make_list Z (rank_window Z data.middleRank data.thetaRegular.isLimitOrdinal)
    data.regular.isCardinal (ZF.v_ordinal_mem_l I Z data.middleRank dt) st small
  have limit := (add_omega_limit I Z data.towerData.omega data.thetaRegular.isCardinal.1
    data.highSum).2
  have dx := hx.2.1 a.delta (by simp [Parameters.highNames])
  obtain ⟨ν,g,nx,gx,enum⟩ := old_list Z data.highRank limit hx.1 (theta_mem C data hx) dx sx h
  obtain ⟨i,iv,gi⟩ := enum.2.2.2 x xs
  exact ⟨s,ν,g,i,st,nx,gx,enum,iv,gi⟩

include data sc in
theorem prepare (wf : WellFounded M.mem)
    (hx : a.HighCond I X) (rd : M.mem ρ a.delta) (ex : M.mem η X) (ed : M.mem η a.delta) :
    ∃ Y μ U, a.HighCond I Y ∧ EndExt M a.delta (V_d I) Y X ∧ M.mem μ Y ∧ M.mem U Y ∧
      M.mem μ a.delta ∧ M.mem ρ μ ∧ M.mem η μ ∧ M.mem a.omega μ ∧ Measure M μ U := by
  have hw := data.towerData.omega
  have std := (std_omega_acc_iff_l K hw).mp (wf.apply _)
  have dt := delta_theta C data
  have rt := data.thetaRegular.isCardinal.1.transitive _ dt _ rd
  obtain ⟨Y,hy,yx,s,sy,ss,rs⟩ := lemma_2_12_native C std data (inaccessible C sc).2.1
    (ZF.v_ordinal_mem_l I Z data.middleRank rt) hx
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
  exact ⟨Y,μ,U,hy,yx,my,uy,md,h.ord.transitive _ dm _ (bd ρ rs rd),em,wm,h⟩

include data sc in
/-- The countable branch of Claim 2.17.2: construction of the extension in
the dense labelling set, for arbitrary ground x and an old cover of it. -/
theorem can_label (wf : WellFounded M.mem) (count : a.kind = .countable) :
    UltimateL.Seed.CanLabel a I := by
  intro x X _ hx cv
  have hw := data.towerData.omega
  have std := (std_omega_acc_iff_l K hw).mp (wf.apply _)
  have ord := data.regular.isCardinal.1
  obtain ⟨ρ,cut⟩ := cut_exists K a.delta X
  have rd := hx.2.2.cut_mem Z data.regular data.above cut
  obtain ⟨V,rv⟩ := ZF.v_exists_l I Z (ord.mem rd)
  obtain ⟨s,η,f,i,st,ex,fx,enum,ie,edge⟩ := old_enumeration C data hx cv
  obtain ⟨Y,μ,U,hy,yx,my,uy,md,rm,em,wm,meas⟩ :=
    prepare C data sc wf hx rd ex enum.2.1
  obtain ⟨W,_,_,p⟩ := (Parameters.Data.posets C data).2
  have dt := delta_theta C data
  have tr := v_transitive_l I data.middleRank
  have mt := tr _ (ZF.v_ordinal_mem_l I Z data.middleRank dt) _ md
  have tm := theta_mem C data hy
  have wy := omega_named Z data.highRank hw
    (v_transitive_l I data.highRank _ (hy.1.1 _ my) _ wm) hy.1
  obtain ⟨L,hL⟩ := make_split Z C (rank_window Z data.middleRank data.thetaRegular.isLimitOrdinal)
    hw wm mt em ((meas.measurable C hw wm).regular_l I Z)
  obtain ⟨S,sy,slice⟩ :=
    old_split Z data.highRank p.limit hy.1 tm wy my (yx.1 _ ex) hL
  obtain ⟨B,ib,station,cf⟩ := slice.2.1 i ie
  have vt := tr _ (ZF.v_mem_l I Z rv data.middleRank (data.thetaRegular.isCardinal.1.transitive
    _ dt _ rd))
  have y : XCond I .countable a.omega a.delta (fun x y => Rd_entry_d x y W) a.high
      a.highNames Y := ⟨hy.1.agree p.agrees,hy.2.1,by rw [← count]; exact hy.2.2⟩
  obtain ⟨H,u,high,progress,ub,trace⟩ :=
    hit C wf meas hw std wm rm rv data.highRank p.limit p.coded p.well vt data.above
      data.regular.isCardinal y my uy tm station (fun a ha => (cof_true Z hw a).mp (cf a ha))
  have hH : a.HighCond I H := ⟨high.1.agree (fun x hx y hy => (p.agrees x hx y hy).symm),
    high.2.1,by rw [count]; exact high.2.2⟩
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
