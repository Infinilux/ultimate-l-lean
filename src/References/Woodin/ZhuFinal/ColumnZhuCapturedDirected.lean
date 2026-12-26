import ColumnZhuCapturedPointSpace

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2500000

/-- Actual capture filter directedness at a fixed Woodin stage.
Both union-support spaces and the new stationary condition are reflected
inside the SAME capture hull. No choice of a smaller spurious space. -/
theorem zhu_captured_directed
    {w χ H c R X d T δ V Q a b : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (count : M.CardinalLessOrEqual I X w)
    (wX : M.mem w X) (vX : M.mem V X)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (wV : M.mem w V)
    (carrier : Ct_carrier_d I w V Q)
    (aQ : M.mem a Q) (bQ : M.mem b Q) (aX : M.mem a X) (bX : M.mem b X)
    (ha : ∃ t, M.mem t a ∧ Ch_hit_d a X t)
    (hb : ∃ t, M.mem t b ∧ Ch_hit_d b X t) :
    ∃ e, M.mem e Q ∧ M.mem e X ∧ (∃ t,M.mem t e ∧ Ch_hit_d e X t) ∧
      Ft_le_d e a ∧ Ft_le_d e b := by
  obtain ⟨A,AX,au⟩ := mh_union_l CM hw reg above hH model sub elem aX
  obtain ⟨B,BX,bu⟩ := mh_union_l CM hw reg above hH model sub elem bX
  obtain ⟨P,PX,pp⟩ := mh_pair_l CM hw reg above hH model sub elem AX BX
  obtain ⟨U,UX,uu⟩ := mh_union_l CM hw reg above hH model sub elem PX
  have asub : M.MemberSubset A U := fun x hx => (uu x).mpr ⟨A,(pp A).mpr (.inl rfl),hx⟩
  have bsub : M.MemberSubset B U := fun x hx => (uu x).mpr ⟨B,(pp B).mpr (.inr rfl),hx⟩
  have aV := ((carrier a).mp aQ).1.1
  have bV := ((carrier b).mp bQ).1.1
  have AV := ft_support_rank_l I Z rank aV au
  have BV := ft_support_rank_l I Z rank bV bu
  obtain ⟨Y,yV,ay,by'⟩ := v_joint_bound_l I rank AV BV
  have UV : M.mem U V := v_subset_mem_l I rank yV (fun x hx => by
    obtain ⟨a,ap,ax⟩ := (uu x).mp hx
    rcases (pp a).mp ap with rfl|rfl
    · exact ay x ax
    · exact by' x ax)
  obtain ⟨S,D,SX,DX,dV,space,dom⟩ := zhu_captured_point_space CM hw
    (ZF.h_transitive_l I Z hH) model sub elem wX UX vX lim rank wV UV
  obtain ⟨t,trace⟩ := sp_inter_exists_l (ZF.modelsKP Z) U X
  obtain ⟨f,fi⟩ := count
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I (show M.MemberSubset t X from fun x hx=>((trace x).mp hx).1)
  have tD : M.mem t D := (dom t).mpr ⟨fun x hx => ((trace x).mp hx).2,
    ZF.exists_compositionInjection Z I gi fi⟩
  obtain ⟨sa,saa,ha⟩ := ha
  obtain ⟨sb,sbb,hb⟩ := hb
  have ta : Sp_inter_d A X sa := fun x => ⟨fun hx=>⟨ha.1 x hx,(au x).mpr (ha.2.1 x hx)⟩,
    fun h=>by obtain ⟨z,za,xz⟩ := (au x).mp h.2; exact ha.2.2 z za x xz h.1⟩
  have tb : Sp_inter_d B X sb := fun x => ⟨fun hx=>⟨hb.1 x hx,(bu x).mpr (hb.2.1 x hx)⟩,
    fun h=>by obtain ⟨z,zb,xz⟩ := (bu x).mp h.2; exact hb.2.2 z zb x xz h.1⟩
  obtain ⟨e,eq,ex,et,hit,lea,leb⟩ := zhu_captured_meet CM hw reg above hH model sub elem
    wX aX bX AX BX UX SX DX rank dV ((ZF.h_transitive_l I Z hH) V (sub.subset V vX))
    carrier aQ bQ au bu asub bsub space dom trace tD saa sbb ta tb
  exact ⟨e,eq,ex,⟨t,et,hit⟩,lea,leb⟩

#print axioms zhu_captured_directed
end UltimateL.RouteCol
