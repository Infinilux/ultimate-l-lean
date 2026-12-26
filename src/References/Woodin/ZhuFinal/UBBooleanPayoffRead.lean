import UBBooleanSplitImage
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

set_predicate RootRead / rootRead_m (A E C D p x) in M using I :=
  ⟪∃ V, Bsem_d(A,E,C,D,x,V) ∧ p ∈ V⟫

set_predicate ResponseOutput / responseOutput_m (w C x y) in M :=
  ⟪Fn0_d(w,w,y) ∧ ∀ i a, rd_entry0_sat_l(i,a,y) ↔ ReadResponse(C,x,i,a)⟫

set_predicate RankPayoffRead / rankPayoffRead_m (w A E C D h δ z O x) in M using Z, Z.1, I :=
  ⟪∃ y u v, ResponseOutput(w,O,x,y) ∧ Fn0_d(w,w,u) ∧ Fn0_d(w,w,v) ∧ GhSplit(w,y,u,v) ∧
    ∃ i ∈ δ, ∃ j ∈ δ, SmallRank(A,E,C,D,h,δ,z,u,i) ∧
      SmallRank(A,E,C,D,h,δ,z,v,j) ∧ i ∈ j⟫

include Z W in
theorem root_read_any_inner (e : FullMap N M) {A E C D p x : N.Domain}
    (wf : Wf_rel_d (e.map A) (e.map E)) :
    RootRead W A E C D p x ↔ RootRead Z (e.map A) (e.map E) (e.map C) (e.map D) (e.map p) (e.map x) := by
  constructor
  · rintro ⟨V,sv,pv⟩
    exact ⟨e.map V,bool_sem_image Z W e sv,e.mem.mpr pv⟩
  · rintro ⟨V,sv,pv⟩
    obtain ⟨V',sv',_⟩ := bsem_exists_unique_l J W (bool_wf_down Z W e wf) C D x
    obtain ⟨U,su,unique⟩ := bsem_exists_unique_l I Z wf (e.map C) (e.map D) (e.map x)
    have eq : V=e.map V' := (unique V sv).trans (unique _ (bool_sem_image Z W e sv')).symm
    exact ⟨V',sv',e.mem.mp (eq ▸ pv)⟩

include Z W in
theorem rank_payoff_any_inner (e : FullMap N M) {w A E C D h δ z O x : N.Domain}
    {R B P g F : M.Domain}
    (hw : N.IsOmega w) (real : Baire_d I (e.map w) R)
    (fx : Fn0_d w w x)
    (wf : Wf_rel_d (e.map A) (e.map E))
    (rank : M.IsSetFunctionFromTo I g R (e.map δ))
    (rg : ∀ y i, Rd_entry_d y i g ↔ M.mem y R ∧
      SmallRank Z (e.map A) (e.map E) (e.map C) (e.map D) (e.map h) (e.map δ) (e.map z) y i)
    (pack : GhPackedOrdinalRank Z (e.map w) R g P)
    (map : Map (M:=M) (e.map w) R F)
    (red : ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y F → (M.mem x B ↔ M.mem y P))
    (resp : ∀ x y, M.mem x R → M.mem y R → Rd_entry_d x y F →
      ∀ i a, Rd_entry_d i a y ↔ ReadResponse (e.map O) x i a) :
    RankPayoffRead W w A E C D h δ z O x ↔ M.mem (e.map x) B := by
  obtain ⟨R₀,smallReal⟩ := baire_exists_l J W hw
  have realImg r (rr : N.mem r R₀) : M.mem (e.map r) R :=
    (real.2 _).mpr (KP.kp_function_from_to_image_l (ZF.modelsKP W) K e.map e.inj e.full ((smallReal.2 r).mp rr))
  have xr0 := (smallReal.2 x).mpr (fn0_function_l (ZF.modelsKP W) fx)
  have xr := realImg x xr0
  obtain ⟨y,yr,xy⟩ := map.1.2.1 (e.map x) xr
  obtain ⟨y',yf',ey⟩ := response_output_down Z W e (fn0_of_function_l K ((real.2 y).mp yr)) (resp _ y xr yr xy)
  have readY : ResponseOutput w O x y' := by
    refine ⟨yf',fun i a=>?_⟩
    exact ((bool_entry_image Z W e).trans (ey.symm ▸ (resp (e.map x) y xr yr xy (e.map i) (e.map a)))).trans (response_image Z W e).symm
  obtain ⟨u,v,ur,vr,spl⟩ := bool_split_decode W smallReal ((smallReal.2 y').mpr (fn0_function_l (ZF.modelsKP W) yf'))
  have uR := realImg u ur
  have vR := realImg v vr
  have up := bool_split_up W Z e smallReal real realImg ((smallReal.2 y').mpr (fn0_function_l (ZF.modelsKP W) yf')) ur vr spl
  have upY : GhSplit Z (e.map w) y (e.map u) (e.map v) := ey ▸ up
  obtain ⟨i,iδ,ui⟩ := rank.2.2 (e.map u) uR
  obtain ⟨j,jδ,vj⟩ := rank.2.2 (e.map v) vR
  obtain ⟨i',i'δ,rfl⟩ := (e.full δ i).mp iδ
  obtain ⟨j',j'δ,rfl⟩ := (e.full δ j).mp jδ
  have ri := (small_rank_image Z W e wf).mpr ((rg _ _).mp ui).2
  have rj := (small_rank_image Z W e wf).mpr ((rg _ _).mp vj).2
  have below : Below (M:=M) g (e.map u) (e.map v) ↔ N.mem i' j' := by
    constructor
    · rintro ⟨a,b,ua,vb,ab⟩
      have ea := rank.1.2 (e.map u) a (e.map i') ua ui
      have eb := rank.1.2 (e.map v) b (e.map j') vb vj
      exact e.mem.mp (ea ▸ eb ▸ ab)
    · intro ab
      exact ⟨e.map i',e.map j',ui,vj,e.mem.mpr ab⟩
  have want := (red _ xr y yr xy).trans ((pack.2 _ _ _ yr uR vR upY).trans below)
  refine ⟨?_,fun b=>?_⟩
  · rintro ⟨y0,u0,v0,yout,uf,vf,spl0,i0,i0δ,j0,j0δ,ri0,rj0,ij0⟩
    have y0R := realImg y0 ((smallReal.2 y0).mpr (fn0_function_l (ZF.modelsKP W) yout.1))
    have u0R := realImg u0 ((smallReal.2 u0).mpr (fn0_function_l (ZF.modelsKP W) uf))
    have v0R := realImg v0 ((smallReal.2 v0).mpr (fn0_function_l (ZF.modelsKP W) vf))
    have yEq : e.map y0=y := by
      apply (fn0_of_function_l K ((real.2 (e.map y0)).mp y0R)).ext_l Z.1 (fn0_of_function_l K ((real.2 y).mp yr))
      intro k kw
      obtain ⟨k',k'w,rfl⟩ := (e.full w k).mp kw
      obtain ⟨a,a'w,ka⟩ := yout.1.2.1 k' k'w
      exact ⟨e.map a,(bool_entry_image Z W e).mp ka,(resp _ y xr yr xy _ _).mpr
        ((response_image Z W e).mp ((yout.2 k' a).mp ka))⟩
    obtain ⟨eu,ev⟩ := gh_split_eq Z real.1 (yEq ▸ bool_split_up W Z e smallReal real realImg
      ((smallReal.2 y0).mpr (fn0_function_l (ZF.modelsKP W) yout.1))
      ((smallReal.2 u0).mpr (fn0_function_l (ZF.modelsKP W) uf))
      ((smallReal.2 v0).mpr (fn0_function_l (ZF.modelsKP W) vf)) spl0) upY
    have iu := (rg _ _).mpr ⟨u0R,(small_rank_image Z W e wf).mp ri0⟩
    have jv := (rg _ _).mpr ⟨v0R,(small_rank_image Z W e wf).mp rj0⟩
    have ii := rank.1.2 (e.map u) (e.map i0) (e.map i') (eu ▸ iu) ui
    have jj := rank.1.2 (e.map v) (e.map j0) (e.map j') (ev ▸ jv) vj
    exact want.mpr (e.mem.mp (ii ▸ jj ▸ e.mem.mpr ij0))
  · exact ⟨y',u,v,readY,fn0_of_function_l (ZF.modelsKP W) ((smallReal.2 u).mp ur),
      fn0_of_function_l (ZF.modelsKP W) ((smallReal.2 v).mp vr),spl,i',i'δ,j',j'δ,ri,rj,want.mp b⟩

#print axioms root_read_any_inner
#print axioms rank_payoff_any_inner
end UltimateL.HODSeat.UBScaleSource
