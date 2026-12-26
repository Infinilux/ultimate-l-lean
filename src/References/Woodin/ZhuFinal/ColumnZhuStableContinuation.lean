import ColumnZhuStableInnerPinned
import ColumnZhuAbsorbedTopTruth
import ColumnZhuQueryOrdinalTrees
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 6000000
attribute [local simp] zhuStableInnerFormula_closed

set_predicate ZhuStableContinuationTop / zhuStableContinuationTop_m (w η deck u) in M using
    Z,Z.1,(zhuStableInnerFormula : Formula 1 3),zhuStableInnerFormula_closed :=
  ⟪∃P Q r o a₀ u₀,fp_product_sat_l(w,η,P,Q)∧rp_name_sat_l(w,η,P,r)∧(∀x∈o,⊥)∧
    check_sat_l(o,deck,a₀)∧check_sat_l(o,u,u₀)∧
      force_at_anchor_sat_l(rowₛ[r, a₀, u₀] , P, Q, P, o, r)⟫

set_predicate ZhuStableContinuationQuery / zhuStableContinuationQuery_m (w a u) in M using Z,Z.1 :=
  ⟪∃η deck,kpair_sat_l(a,η,deck)∧ZhuStableContinuationTop(w,η,deck,u)⟫

/-- Genuine fixed query for the stationary-tower tree production.
The checked packet is the product height function paired with one
literal old-real/certificate/condition deck. -/
noncomputable def zhuStableContinuationFormula:Formula 1 4:=
  zhuStableContinuationQuery_m (.bound 1) (.bound 2) (.bound 3)

theorem zhuStableContinuationFormula_closed:zhuStableContinuationFormula.FreeClosed:=
  zhuStableContinuationQuery_m_freeClosed _ _ _ rfl rfl rfl

theorem zhuStableContinuationFormula_read (ρ:Env M 4):
    Formula.satisfies ρ zhuStableContinuationFormula↔ZhuStableContinuationQuery Z (ρ.bound 1) (ρ.bound 2) (ρ.bound 3):=by
  simp only [zhuStableContinuationFormula,zhuStableContinuationQuery_sat_l Z]
  rfl

theorem zhu_stable_continuation_packet_read {w a η deck u:M.Domain}(pk:KPair_d M a η deck):
    ZhuStableContinuationQuery Z w a u↔ZhuStableContinuationTop Z w η deck u:=by
  constructor
  · rintro ⟨η',d',pk',yes⟩
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M pk pk'
    exact yes
  · intro yes
    exact ⟨η,deck,pk,yes⟩

include Z in
theorem zhu_stable_continuation_top_read {w η deck u P Q r o a₀ u₀:M.Domain}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)
    (pr:Fp_product_d Z w η P Q)(rp:Rp_name_d Z w η P r)
    (cka:Check_d M o deck a₀)(cku:Check_d M o u u₀):
    ZhuStableContinuationTop Z w η deck u↔
      Forces_d M P Q P zhuStableInnerFormula (⟨fun i=>[r,a₀,u₀].get i,fun _=>r⟩:Env M 3) o:=by
  have rowEq:(fun i:Fin 3=>Surface.sp_cons r (Surface.sp_cons a₀ (Surface.sp_cons u₀ Fin.elim0)) i)=
      (fun i:Fin 3=>[r,a₀,u₀].get i):=by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))) i
  refine ⟨?_,fun h=>⟨P,Q,r,o,a₀,u₀,pr,rp,empty,cka,cku,
    (forces_env_l Z.1 _ zhuStableInnerFormula_closed _ _ (fun i=>congrFun rowEq.symm i) o).mp h⟩⟩
  rintro ⟨P',Q',r',o',a₁,u₁,pr',rp',empty',cka',cku',h⟩
  have eqP:P'=P:=Z.1.eq_of_same_members _ _ fun p=>(pr'.conditions p).trans (pr.conditions p).symm
  subst P'
  have eqr:r'=r:=rp'.unique_l Z rp
  subst r'
  have eqo:o'=o:=Z.1.eq_of_same_members _ _ fun a=>⟨fun h=>(empty' a h).elim,fun h=>(empty a h).elim⟩
  subst o'
  have same {a b c} (hb:Check_d M o a b)(hc:Check_d M o a c):b=c:=
    check_unique_l M Z.1 (check_ind_l M Z) o a b c hb hc
  obtain rfl:=same cka cka'
  obtain rfl:=same cku cku'
  obtain ⟨oP,_⟩:=pr.empty_top_l Z hw empty
  let ρ:Env M 3:=⟨fun i=>[r,a₀,u₀].get i,fun _=>r⟩
  have names (i:Fin 3):Name_d M P (ρ.bound i):=
    Fin.cases rp.name (Fin.cases (check_name_l M (check_range_l M Z) oP cka)
      (Fin.cases (check_name_l M (check_range_l M Z) oP cku) (fun i=>i.elim0))) i
  have nt (t:Term 3):Name_d M P (t.eval ρ):=by
    cases t with
    | bound i=>exact names i
    | free i=>exact rp.name
  have order p q (_:M.mem p P) (_:M.mem q P):=(pr'.order p q).trans (pr.order p q).symm
  exact (forces_order_l order Z zhuStableInnerFormula ρ nt o oP).mp
    ((forces_env_l Z.1 _ zhuStableInnerFormula_closed _ _ (fun i=>congrFun rowEq i) o).mp h)

#print axioms zhuStableContinuationFormula_read
#print axioms zhu_stable_continuation_packet_read
#print axioms zhu_stable_continuation_top_read
end UltimateL.RouteCol
