import UBDerivedProbeUnionOldBranch
import UBDerivedPureBranchFusion
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (ZM:M.Models ZF)
local_alias "K"=>ZF.modelsKP ZM
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 4000000

set_predicate VpComplementHC / vp_complement_hc_m (w R Y F T S B) in M using ZM,ZM.1,I :=
  ⟪Tree_d(F,T)∧Tree_d(F,S)∧B⊆R∧∀x∈R,
    (Tp_projection_d(w,w,Y,F,T,x)↔x∈B)∧(Tp_projection_d(w,w,Y,F,S,x)↔x∉B)∧
    ∃q,HCActual(w,q)∧spw_fn(q,w,Y)∧(Branch_d(F,T,q)∨Branch_d(F,S,q))∧
      Formula.satisfies_isLeftFunctionProjection_iff(x,q,w,w)⟫

variable {W N:Structure.{0}} (CW:W.Models ZFC)(ZN:N.Models ZF)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "J"=>kp_pair_l (ZF.modelsKP Z)
local_alias "L"=>kp_pair_l (ZF.modelsKP ZN)

include ZM CW ZN in
theorem vp_probe_union_pair_in_model (m:FullMap M N)(i:FullMap W N)
    (allOrd:∀y,N.IsOrdinal y→∃a,M.IsOrdinal a∧m.map a=y)
    {ω Rm:M.Domain}(real:Baire_d I ω Rm)
    {w R B lam H X G A Γ Y F d HT HS Tp Tn:W.Domain}
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (u:VpProbeUnionData CW w R B lam H X G A Γ Y F d HT HS Tp Tn)
    (cover:∀x,M.mem x Rm→∃b,N.mem (m.map x) (m.map Rm)∧
      HCActual (M:=N) (i.map w) (m.map b)∧
      N.IsSetFunctionFromTo L (m.map b) (i.map w) (i.map Y)∧
      (Branch_d (i.map F) (i.map Tp) (m.map b)∨Branch_d (i.map F) (i.map Tn) (m.map b))∧
      N.IsLeftFunctionProjection L (m.map x) (m.map b) (i.map w) (i.map w)):
    ∃lam0 Γ₀ Y₀ F₀,M.IsOrdinal lam0∧M.IsCartesianProduct I Γ₀ lam0 lam0∧
      M.IsCartesianProduct I Y₀ ω Γ₀∧Fseq_space_d I ω Y₀ F₀∧
      m.map lam0=i.map lam∧m.map Y₀=i.map Y∧m.map F₀=i.map F∧
      ∃ B₀,VpComplementHC ZN (m.map ω) (m.map Rm) (m.map Y₀) (m.map F₀) (i.map Tp) (i.map Tn) B₀:=by
  let KN:=ZF.modelsKP ZN
  have wN:=image_omega_kp_l i.map i.inj i.full Z KN hw
  have ωN:=image_omega_kp_l m.map m.inj m.full ZM KN real.1
  have we:i.map w=m.map ω:=wN.eq_l ZN.1 ωN
  obtain ⟨lam0,oLam,lamEq⟩:=allOrd (i.map lam) ((KP.kp_ord_image_l (ZF.modelsKP Z) KN i.map i.inj i.full).mp ol)
  obtain ⟨Γ₀,gp⟩:=ZF.exists_cartesianProduct ZM I lam0 lam0
  have gN:=image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair KN) m.map m.inj m.full gp
  have gi:=image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair KN) i.map i.inj i.full u.tags
  have ge:m.map Γ₀=i.map Γ:=ZN.1.eq_of_same_members _ _ fun z=>(gN z).trans (lamEq.symm ▸ Iff.symm (gi z))
  obtain ⟨Y₀,yp⟩:=ZF.exists_cartesianProduct ZM I ω Γ₀
  have yN:=image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair KN) m.map m.inj m.full yp
  have yi:=image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair KN) i.map i.inj i.full u.alphabet
  have ye:m.map Y₀=i.map Y:=ZN.1.eq_of_same_members _ _ fun z=> (yN z).trans (we ▸ ge.symm ▸ Iff.symm (yi z))
  obtain ⟨F₀,fs⟩:=ZF.fseq_space_exists_l I ZM real.1 Y₀
  have fN:=image_fseq_l ZM ZN m.map m.inj m.full real.1 ωN fs
  have fi:=image_fseq_l Z ZN i.map i.inj i.full hw wN u.words
  have fe:m.map F₀=i.map F:=ZN.1.eq_of_same_members _ _ fun z=> (fN z).trans (we ▸ ye.symm ▸ Iff.symm (fi z))
  have disj:=tp_disjoint_image_l Z ZN i.map i.inj i.full hw wN (ZFC.dc_l J CW hw)
    u.alphabet u.alphabet u.words u.words u.posTree u.negTree (by
      intro x hx nx
      obtain ⟨b,bf,bt,bx⟩:=hx
      have xr:Fn0_d w w x:=fn0_of_function_l (ZF.modelsKP Z) bx.1
      exact u.negative x xr nx (u.positive x xr ⟨b,bf,bt,bx⟩))
  let RW:=m.map Rm
  let ww:=i.map w
  let YY:=i.map Y
  let FF:=i.map F
  let TT:=i.map Tp
  obtainₛ B₀,br:=⟪x∈RW | Tp_projection_d(ww,ww,YY,FF,TT,x)⟫ using L
  refine ⟨lam0,Γ₀,Y₀,F₀,oLam,gp,yp,fs,lamEq,ye,fe, B₀,?_⟩
  rw [ye,fe,←we]
  refine ⟨image_tree_l i.map i.inj i.full u.posTree,image_tree_l i.map i.inj i.full u.negTree,
    fun x xb=>((br x).mp xb).1,?_⟩
  intro x xr
  obtain ⟨x₀,xr₀,rfl⟩:=(m.full Rm x).mp xr
  obtain ⟨b,_,bhc,bf,bb,bx⟩:=cover x₀ xr₀
  refine ⟨(br (m.map x₀)).trans (and_iff_right xr) |>.symm,?_,m.map b,bhc,bf,bb,bx⟩
  constructor
  · intro npos pos
    exact disj (m.map x₀) ((br _).mp pos).2 npos
  · intro no
    rcases bb with yes|no'
    · exact (no ((br _).mpr ⟨xr,m.map b,bf,yes,bx⟩)).elim
    · exact ⟨m.map b,bf,no',bx⟩

#print axioms vp_probe_union_pair_in_model
end UltimateL.HODSeat.RelativeDegree.Vopenka
