import UBStrongCodeStructural
import ColumnCheckAnchor
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2200000

/- Literal weighted name evaluation in an arbitrary full ground
submodel, not merely HOD of the ambient universe. -/
include Z W in
theorem vp_external_weighted_value {P L z b D τ : N.Domain} {H : M.Domain}
    (O : Cond_order_d N P L z) (hs : M.MemberSubset H (e.map P))
    (gen : Generic_d N P L z (fun p=>M.mem (e.map p) H))
    (hb : M.mem (e.map b) H)
    (j : FullMap (extension_l N W P L z (fun p=>M.mem (e.map p) H)) M)
    (law : ∀ x,ActualQValue W e P L z H x (j.map x))
    (rows : ∀ s q,Entry_d N s q τ ↔ ∃ k,Entry_d N q k D ∧ Check_d N b k s)
    {x} (tx : Qval_d N P L z (fun p=>M.mem (e.map p) H) τ x) :
    ∀ k,M.mem k (j.map x) ↔ ∃ q,M.mem q H ∧ Rd_entry_d q k (e.map D) := by
  intro k
  constructor
  · intro kx
    obtain ⟨v,vx,eq⟩ := (j.full x k).mp kx
    obtain ⟨s,q,sq,qH,sv⟩ := (qval_mem_l O W gen tx).mp vx
    obtain ⟨k',qk',ck⟩ := (rows s q).mp sq
    have same := checked_name_matches_ground_anchor Z W e O hs gen hb j law ck sv
    exact ⟨e.map q,qH,eq ▸ same.symm ▸
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 q k' D).mp qk'⟩
  · rintro ⟨q,qH,qk⟩
    obtain ⟨q',k',qk',eqQ,eqK⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full qk
    have bb := (gen.proper b hb).1
    obtain ⟨s,ck,ns,_⟩ := zf_check_l N W bb k'
    have sq := (rows s q').mpr ⟨k',qk',ck⟩
    obtain ⟨v,sv⟩ := name_value_l (R:=L) (z:=z) (U:=fun p=>M.mem (e.map p) H) ns
    have same := checked_name_matches_ground_anchor Z W e O hs gen hb j law ck sv
    exact eqK ▸ same ▸ j.mem.mpr ((qval_mem_l O W gen tx).mpr ⟨s,q',sq,eqQ.symm ▸ qH,sv⟩)

/- The very same source forcing for the same fixed L(S,y) formula
is correct for an actual generic over an arbitrary full ground
having all ordinals. -/
include Z W in
theorem vp_external_forcing_payoff {P L z b D s σ τ : N.Domain} {H y : M.Domain}
    (O : Cond_order_d N P L z) (hs : M.MemberSubset H (e.map P))
    (gen : Generic_d N P L z (fun p=>M.mem (e.map p) H))
    (hb : M.mem (e.map b) H)
    (allOrd : ∀ α,M.IsOrdinal α → ∃ a,N.IsOrdinal a ∧ e.map a=α)
    (ck : Check_d N b s σ) (ns : Name_d N P σ) (nt : Name_d N P τ)
    (rows : ∀ s q,Entry_d N s q τ ↔ ∃ k,Entry_d N q k D ∧ Check_d N b k s)
    (val : ∀ k,M.mem k y ↔ ∃ q,M.mem q H ∧ Rd_entry_d q k (e.map D))
    (φ : Formula 1 2) (closed : φ.FreeClosed) (sign : Bool) :
    let ψ := if sign then vpPay_m φ else .neg (vpPay_m φ)
    let ρ : Env N 2 := ⟨fun i=>[σ,τ].get i,fun _=>σ⟩
    let η : Env M 2 := ⟨fun i=>[e.map s,y].get i,fun _=>e.map s⟩
    (∃ p,M.mem (e.map p) H ∧ Forces_d N P L z ψ ρ p) ↔ Formula.satisfies η ψ := by
  intro ψ ρ η
  let G : N.Domain → Prop := fun p=>M.mem (e.map p) H
  let E := extension_l N W P L z G
  let ZE := preserves_zf_l O W gen
  obtain ⟨j,law⟩ := actual_generic_full_map W Z e O hs gen
  have ord α (oa : M.IsOrdinal α) : ∃ v,E.IsOrdinal v ∧ j.map v=α := by
    obtain ⟨a,_,ea⟩ := allOrd α oa
    obtain ⟨v,b',t',hb',ck',tx'⟩ := gval_exists_l W gen a
    have eq := checked_name_matches_ground_anchor Z W e O hs gen hb' j law ck' tx'
    exact ⟨v,(KP.kp_ord_image_l (ZF.modelsKP ZE) K j.map j.inj j.full).mpr
      ((eq.trans ea).symm ▸ oa),eq.trans ea⟩
  obtain ⟨a,av⟩ := name_value_l (R:=L) (z:=z) (U:=G) ns
  obtain ⟨x,xv⟩ := name_value_l (R:=L) (z:=z) (U:=G) nt
  have ae := checked_name_matches_ground_anchor Z W e O hs gen hb j law ck av
  have xe : j.map x=y := Z.1.eq_of_same_members _ _ fun k=>
    (vp_external_weighted_value Z W e O hs gen hb j law rows xv k).trans (val k).symm
  let μ : Env E 2 := ⟨fun i=>[a,x].get i,fun _=>a⟩
  have vals : Env_val_d W ρ μ := by
    intro u
    cases u with
    | bound i => exact Fin.cases av (Fin.cases xv (fun i=>i.elim0)) i
    | free _ => exact av
  have same : (image_env_l j.map μ).bound = η.bound := by
    funext i
    exact Fin.cases ae (Fin.cases xe (fun i=>i.elim0)) i
  have pc := vpPay_closed φ closed
  have ps : ψ.FreeClosed := by cases sign <;> exact pc
  have transfer : Formula.satisfies μ ψ ↔ Formula.satisfies η ψ := by
    have eq := vpPay_image Z ZE j ord φ closed μ
    cases sign
    · exact (not_congr eq).trans (Formula.closed_env_l ψ ps same)
    · exact eq.trans (Formula.closed_env_l ψ ps same)
  exact (forcing_truth_l O W gen ψ ps ρ μ vals).trans transfer

#print axioms vp_external_weighted_value
#print axioms vp_external_forcing_payoff
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
