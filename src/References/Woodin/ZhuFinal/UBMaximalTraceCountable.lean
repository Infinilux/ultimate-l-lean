import UBPointedTwoGenericDescent
import YesMetaZFC.Model.Forcing.Extension.Generic
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4200000

/-- Actual maximal-code trace representation on a countably enumerable
ZF model. There is no external wellfoundedness hypothesis. The
external enumeration supplies a single genuine product generic;
both factor traces are constructed natively and descend to the
original relative model. The degree-equivalence premise will be
discharged by the separate 9.6.5 argument. -/
theorem vp_trace_representation_countable
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {w R S U A c γ Y I δ k T : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ordS : ∀ a,M.mem a S→M.IsOrdinal a)
    (oγ : M.IsOrdinal γ) (wg : M.MemberSubset w γ) (sg : M.MemberSubset S γ)
    (cr : M.mem c R)
    (rank : VpRankTable Z R S γ Y I δ k)
    (code : VpCodeImage (M:=M) R S I δ k U)
    (capture : ∀ x T d a,M.mem x R → RelLe S c x → Seed (M:=M) S x T → RelDegree R S x d →
      (∀y,M.mem y a ↔ M.mem y A ∧ M.mem y d) → La_d T a)
    (asub : M.MemberSubset A R)
    (same : ∀ x y,M.mem x R → M.mem y R → (RelLe S x y ↔ RelLe U x y))
    (seed : Seed (M:=M) U R T) :
    La_d T A := by
  let N := relativeModel Z T
  let W := la_model_zf_l T Z seed.transitive
  let J0 := kp_pair_l (ZF.modelsKP W)
  let j : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let U0 : N.Domain := ⟨U,seed.contains_left Z⟩
  let R0 : N.Domain := ⟨R,seed.contains_right Z⟩
  let w0 : N.Domain := ⟨w,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive (real.1.isOrdinal K)⟩
  have hw0 := la_omega_l T Z seed.transitive real.1
  have ords a (oa : M.IsOrdinal a) : ∃ i,j.map i=a :=
    ⟨⟨a,la_ordinal_l T (ZF.models_kpi_l Z) seed.transitive oa⟩,rfl⟩
  obtain ⟨F0,F0space⟩ := ZF.fseq_space_exists_l J0 W hw0 w0
  let F := j.map F0
  have space : Fseq_space_d J w w F := finite_natural_space_image Z W j hw0 F0space
  obtain ⟨idx,num⟩ := gs_number_exists_l J Z real.1 space
  obtainₛ P,pc := ⟪p ∈ 𝒫(R) | RelPositive(R,S,p)⟫
  obtainₛ L,_rel,po := ⟪p,q ∈ P | p ⊆ q⟫ using J
  obtain ⟨Q,LQ,bmap,qlaw,qorder,binj,bodies,refl,dense⟩ :=
    vp_pointed_dense_embedding Z real ad dc ordS space pc
  have bigQ := vp_subset_cond_order Z qorder
  obtain ⟨Q0,L0,qeq,q0law,order0,qo,ordeq⟩ :=
    vp_inner_pointed_poset Z W j (w:=w0) (R:=R0) (F:=F0) (U:=U0) (S:=S) real space ords same qlaw qorder
  obtain ⟨C,V,prod,prodord⟩ := product_order_l Z bigQ bigQ
  have Rpos : M.mem R P := (pc R).mpr ⟨fun _ h=>h,fun x xr=>⟨x,xr,xr,rel_le_refl Z S x⟩⟩
  obtain ⟨q,p,qQ,qp,pR⟩ := dense R Rpos
  obtain ⟨cprod,cpr⟩ := J.total q q
  have cC := (prod.pair cprod).mpr ⟨q,qQ,q,qQ,cpr⟩
  obtain ⟨G,generic,cG⟩ := internal_generic_l prodord enum onto cC (fun e=>KP.mem_irrefl_d K C (e ▸ cC))
  let E := extension_l M Z C V C G
  have ZE : E.Models ZF := preserves_zf_l prodord Z generic
  obtain ⟨em,checks,full,inj,eord⟩ := check_map_ordinals_l prodord Z generic cG
  let e : FullMap M E := ⟨em,inj,full⟩
  obtain ⟨H,hr,_⟩ := generic.value_set_l Z prodord e.map (fun a=>
    (gval_check_map_l prodord Z generic cG e.map checks a (e.map a)).mpr rfl)
  have hr' s : E.mem (e.map s) H ↔ G s := (hr _).trans
    ⟨fun ⟨p,pg,eq⟩=>e.inj eq ▸ pg,fun sg=>⟨s,sg,rfl⟩⟩
  have Hsub : E.MemberSubset H (e.map C) := by
    intro x xH
    obtain ⟨p,pg,ep⟩ := (hr x).mp xH
    exact ep ▸ e.mem.mpr (generic.proper p pg).1
  have gen : Generic_d M C V C (fun s=>E.mem (e.map s) H) := by
    have eq : (fun s=>E.mem (e.map s) H)=G := funext fun s=>propext (hr' s)
    exact eq.symm ▸ generic
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtain ⟨a0,eA⟩ := vp_two_generic_descent Z W ZE j e (X:=R0) qeq
    (fun t u _ _=>ordeq t u) qo bigQ prod Hsub gen asub
    (fun Gt GtSub GtGen=>by
      obtain ⟨Hp,HpSub,hread,genP⟩ := vp_actual_generic_image Z ZE e po qorder binj.1 refl dense GtSub GtGen
      obtain ⟨r,rf,read⟩ := vp_positive_generic_real Z ZE e real ad dc pc po HpSub genP
      obtain ⟨a,trace,atr⟩ := actual_positive_trace_capture Z ZE e real ad dc ordS (wg o ow) oe oγ wg sg cr
        pc po HpSub genP rank.space rank.ordinal rank.inv rank.fn rank.onto rank.read code rf read capture
      have vote := vp_generic_tree_vote Z e binj.1 GtSub bodies hread read
      exact vp_inner_trace_capture Z W ZE j e (w:=w0) (R:=R0) (F:=F0) (U:=U0) real
        (fun t tq=>(q0law t).mp tq |>.1) qeq (fun t u _ _=>ordeq t u) qo ords
        (fun b bo=>(eord b).mp bo) GtSub GtGen rf vote trace asub atr)
  exact eA ▸ a0.property

#print axioms vp_trace_representation_countable
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
