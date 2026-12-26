import UBMaximalOrdinalDense
import YesMetaZFC.SetTheory.Descriptive.Tree.HistoryTree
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
set_option maxHeartbeats 1800000

/-- Pointwise finite continuity of the actual response strategy
on the model's own finite histories. -/
theorem vp_follows_prefix_agree {w T σ r s n : M.Domain}
    (hw : M.IsOmega w) (nw : M.mem n w)
    (σf : M.IsSetFunctionFromTo J σ T w)
    (rf : M.IsSetFunctionFromTo J r w w) (sf : M.IsSetFunctionFromTo J s w w)
    (rwin : Gm_follows_d J false w σ r) (swin : Gm_follows_d J false w σ s)
    (opp : ∀ i,M.mem i n → Gm_turn_d J true w i → ∀ a b,Rd_entry_d i a r → Rd_entry_d i b s → a=b) :
    ∀ i,M.mem i n → ∀ a b,Rd_entry_d i a r → Rd_entry_d i b s → a=b := by
  classical
  obtainₛ D,dr := ⟪i ∈ n | ∃ a b,rd_entry0_sat_l(i,a,r) ∧ rd_entry0_sat_l(i,b,s) ∧ a ≠ b⟫
  intro i iN a b ia ib
  apply Classical.byContradiction
  intro ne
  have iD := (dr i).mpr ⟨iN,a,b,ia,ib,ne⟩
  obtain ⟨j,jD,least⟩ := KP.mem_minimal_exists_d K ⟨i,iD⟩
  obtain ⟨jn,u,v,ju,jv,uv⟩ := (dr j).mp jD
  have jW := (hw.isOrdinal K).transitive n nw j jn
  have eqprev k (kj : M.mem k j) p q (kp : Rd_entry_d k p r) (kq : Rd_entry_d k q s) : p=q := by
    apply Classical.byContradiction
    intro no
    exact least k ((dr k).mpr ⟨(hw.members_areOrdinals K n nw).transitive j jn k kj,p,q,kp,kq,
      no⟩) kj
  by_cases ev : Gm_turn_d J true w j
  · exact uv (opp j jn ev u v ju jv)
  · obtain ⟨t,tf,tr,_⟩ := ds_prefix_l J Z hw rf jW
    obtain ⟨t',tf',ts,_⟩ := ds_prefix_l J Z hw sf jW
    have tt' : t=t' := by
      apply tf.1.1.eq_of_pairMember_iff Z.1 tf'.1.1
      intro k p
      constructor
      · intro kp
        obtain ⟨kj,kr⟩ := (tr.2 k p).mp kp
        obtain ⟨q,_,ks⟩ := sf.2.2 k ((hw.isOrdinal K).transitive j jW k kj)
        have eq := eqprev k kj p q kr ks
        exact eq.symm ▸ (ts.2 k q).mpr ⟨kj,ks⟩
      · intro kp
        obtain ⟨kj,ks⟩ := (ts.2 k p).mp kp
        obtain ⟨q,_,kr⟩ := rf.2.2 k ((hw.isOrdinal K).transitive j jW k kj)
        have eq := eqprev k kj q p kr ks
        exact eq ▸ (tr.2 k q).mpr ⟨kj,kr⟩
    have turn : Gm_turn_d J false w j := ev
    have rx := rwin j jW turn t tr u ju
    have sx := swin j jW turn t' ts v jv
    exact uv (σf.1.2 t u v rx (tt'.symm ▸ sx))

#print axioms vp_follows_prefix_agree
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
