import UBScaleTowerCoverage
import UBScaleActualMSNodes

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
section Elementary
variable {M N : Structure.{u}} (Z : M.Models ZF) (W : N.Models ZF)
variable (h : M.Domain → N.Domain) (el : ModelElementary h)

include Z W el in
theorem elementary_rq_chart {D θ U G α q : M.Domain}
    (chart : Rq_ordinal_quotient_d Z D θ U G α q) :
    Rq_ordinal_quotient_d W (h D) (h θ) (h U) (h G) (h α) (h q) := by
  let ρ : Env M 6 := ⟨fun i => [D,θ,U,G,α,q].get i,fun _ => D⟩
  let φ := rq_ordinal_spec_m (.bound (0:Fin 6)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have cl : φ.FreeClosed := by apply rq_ordinal_spec_m_freeClosed <;> rfl
  exact (rq_ordinal_spec_l W).mp ((rq_ordinal_spec_sat_l W (image_env_l h ρ) ..).mp
    ((el φ cl ρ).mp ((rq_ordinal_spec_sat_l Z ρ ..).mpr ((rq_ordinal_spec_l Z).mpr chart))))

include Z W el in
theorem elementary_push {D E U V t : M.Domain}
    (push : Ed_push_d E D V t U) :
    Ed_push_d (h E) (h D) (h V) (h t) (h U) := by
  let ρ : Env M 5 := ⟨fun i => [E,D,V,t,U].get i,fun _ => D⟩
  let φ := ed_push_m (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have cl : φ.FreeClosed := by apply ed_push_m_freeClosed <;> rfl
  exact (ed_push_sat_l W.1 (image_env_l h ρ) ..).mp
    ((el φ cl ρ).mp ((ed_push_sat_l Z.1 ρ ..).mpr push))

include el in
theorem elementary_ultra {D U : M.Domain}
    (u : FilterZF.Maximal_d (ℳ:=M) D U) :
    FilterZF.Maximal_d (ℳ:=N) (h D) (h U) := by
  let ρ : Env M 2 := ⟨fun i => [D,U].get i,fun _ => D⟩
  let φ := FilterZF.maximal_m (.bound (0:Fin 2)) (.bound 1)
  have cl : φ.FreeClosed := by apply FilterZF.maximal_m_freeClosed <;> rfl
  exact (FilterZF.maximal_sat_d (image_env_l h ρ) ..).mp
    ((el φ cl ρ).mp ((FilterZF.maximal_sat_d ρ ..).mpr u))

include Z W el in
theorem elementary_quad {c D G α q : M.Domain} (quad : Rd_quad_d c D G α q) :
    Rd_quad_d (h c) (h D) (h G) (h α) (h q) := by
  let ρ : Env M 5 := ⟨fun i => [c,D,G,α,q].get i,fun _ => c⟩
  let φ := rd_quad_m (.bound (0:Fin 5)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have cl : φ.FreeClosed := by apply rd_quad_m_freeClosed <;> rfl
  exact (rd_quad_sat_l W.1 (image_env_l h ρ) ..).mp
    ((el φ cl ρ).mp ((rd_quad_sat_l Z.1 ρ ..).mpr quad))

end Elementary
section Bridge
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP ZC)
variable {w δ V P R b : M.Domain} {J : M.Domain → Prop}
    (hw : M.IsOmega w) (woodin : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P R P J)
local_alias "N" => ft_structure_l ZC order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "O" => ct_order_l ZC carrier order
local_alias "E" => extension_l M ZC P R P J
local_alias "ZE" => preserves_zf_l O ZC gen
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)

variable (e : CheckedMap M E) (ground : ∀ a, Gval_d M P R P J a (e.map a))
    (π : CheckedMap N E)
    (copies : ∀ p, Ct_copy_d C order gen e.map p (π.map p))
    (h : M.Domain → N.Domain) (images : ∀ a, Ft_image_d ZC order gen a (h a))
    (el : ModelElementary h)
    (hb : J b) (ec : ∀ a t, Check_d M b a t → Qval_d M P R P J t (e.map a))

variable {κ μ k θ : M.Domain}
    (δκ : M.mem δ κ) (oκ : M.IsOrdinal κ)
    (inside : M.mem μ κ) (small : M.IsSetInjectionFromTo I k P μ)
    (fixθ : π.map (h θ)=e.map θ)

structure TowerRowBridge (D U G α q : M.Domain) (U' G' q' jgraph : E.Domain) : Prop where
  lifted : FilterZF.Maximal_d (ℳ:=E) (e.map D) U'
  basis : ∀ A, E.mem A U' ↔ E.MemberSubset A (e.map D) ∧ ∃ B, M.mem B U ∧ E.MemberSubset (e.map B) A
  source : Rq_ordinal_quotient_d ZE (e.map D) (e.map θ) U' G' (e.map α) q'
  target : RestrictedRankChart ZE (π.map (h D)) (e.map θ) (π.map (h U))
      (π.map (h G)) (π.map (h α)) (π.map (h q))
  old : ∀ f a, Rd_entry_d f a q → Rd_entry_d (e.map f) (e.map a) q'
  jfunction : E.IsSetFunctionFromTo IE jgraph (e.map D) (π.map (h D))
  jread : ∀ a, M.mem a D → Rd_entry_d (e.map a) (π.map (h a)) jgraph
  core : CorePullback U' (π.map (h U)) jgraph
  left : ∀ f, E.mem f G' → ∃ g, E.mem g (π.map (h G)) ∧ ModMatch (e.map θ) U' jgraph f g
  right : ∀ g, E.mem g (π.map (h G)) → ∃ f, E.mem f G' ∧ ModMatch (e.map θ) U' jgraph f g

include C hw woodin rank carrier order gen e ground π copies h images el hb ec δκ oκ inside small fixθ in
theorem tower_row_bridge {D U G α q : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) D U) (complete : Ed_complete_d κ D U)
    (chart : Rq_ordinal_quotient_d ZC D θ U G α q) :
    ∃ U' G' q' jgraph, TowerRowBridge C carrier order gen e π h (θ:=θ) D U G α q U' G' q' jgraph := by
  have tc := elementary_rq_chart ZC ZN h el chart
  obtain ⟨U',G',q',ul',co',basis,ch,old⟩ :=
    rq_forcing_quotient_l C O gen hb e.inj e.full ec inside small ultra complete chart
  have trace A : E.mem (e.map A) U' ↔ M.mem A U :=
    (rq_basis_image_mem_l e.map e.inj e.full ultra.1 basis).symm
  obtain ⟨jg,jf,jr⟩ := tower_restriction_table C hw woodin rank carrier order gen e ground π copies h images D
  have core := tower_ground_core C hw woodin rank carrier order gen e π h images ultra complete δκ oκ trace jr
  have target := (RestrictedRankChart.ofRq ZN tc).checked_image ZN ZE π
  rw [fixθ] at target
  refine ⟨U',G',q',jg,ul',basis,ch,target,fun f a => (old f a).mp,jf,jr,core,?_,?_⟩
  · intro f fg
    obtain ⟨g,gg,mat⟩ := tower_left_cover C hw woodin rank carrier order gen e ground π copies h images
      hb ec fixθ ultra complete inside small trace jr ((ch.space f).mp fg)
    exact ⟨π.map g,π.mem.mpr ((tc.space g).mpr (fn0_function_l (ZF.modelsKP ZN) gg)),mat⟩
  · intro g gg
    obtain ⟨g,gg₀,rfl⟩ := (π.full (h G) g).mp gg
    obtain ⟨f,ff,mat⟩ := tower_right_cover C hw rank carrier order gen e π h fixθ
      ((trace D).mpr ultra.1.2.1) jf (fn0_of_function_l (ZF.modelsKP ZN) ((tc.space g).mp gg₀))
    exact ⟨f,(ch.space f).mpr ff,mat⟩

include C in
theorem TowerRowBridge.rank_identity {D U G α q : M.Domain} {U' G' q' jg : E.Domain}
    (row : TowerRowBridge C carrier order gen e π h (θ:=θ) D U G α q U' G' q' jg) :
    e.map α=π.map (h α) :=
  (core_matches_rank_identity ZE (RestrictedRankChart.ofRq ZE row.source) row.target
    row.lifted.1 row.jfunction.1 row.core row.left row.right).1

include C hw woodin rank carrier order gen e ground π copies h images el hb ec δκ oκ inside small fixθ in
theorem tower_paired_steps
    {D₀ D₁ U₀ U₁ G₀ G₁ α₀ α₁ q₀ q₁ t : M.Domain}
    (u₀ : FilterZF.Maximal_d (ℳ:=M) D₀ U₀) (u₁ : FilterZF.Maximal_d (ℳ:=M) D₁ U₁)
    (c₀ : Ed_complete_d κ D₀ U₀) (c₁ : Ed_complete_d κ D₁ U₁)
    (qdef₀ : Rq_ordinal_quotient_d ZC D₀ θ U₀ G₀ α₀ q₀)
    (qdef₁ : Rq_ordinal_quotient_d ZC D₁ θ U₁ G₁ α₁ q₁)
    (tf : Fn0_d D₁ D₀ t) (push : Ed_push_d D₁ D₀ U₁ t U₀)
    {a b : M.Domain} {a' b' : N.Domain} (ea : e.map a=π.map a') (eb : e.map b=π.map b') :
    (∃ z, Rq_lift_value_d D₁ D₀ θ t q₀ q₁ a z ∧ M.mem b z) ↔
    ∃ z', Rq_lift_value_d (h D₁) (h D₀) (h θ) (h t) (h q₀) (h q₁) a' z' ∧ N.mem b' z' := by
  obtain ⟨V₀,H₀,r₀,j₀,row₀⟩ := tower_row_bridge C hw woodin rank carrier order gen
    e ground π copies h images el hb ec δκ oκ inside small fixθ u₀ c₀ qdef₀
  obtain ⟨V₁,H₁,r₁,j₁,row₁⟩ := tower_row_bridge C hw woodin rank carrier order gen
    e ground π copies h images el hb ec δκ oκ inside small fixθ u₁ c₁ qdef₁
  have αeq := row₀.rank_identity C
  have bnd : M.mem a α₀ ↔ N.mem a' (h α₀) := by
    constructor
    · intro aa
      exact π.mem.mp (ea ▸ αeq ▸ e.mem.mpr aa)
    · intro aa
      exact e.mem.mp (ea.symm ▸ αeq.symm ▸ π.mem.mpr aa)
  have ht := elementary_fn ZC ZN h el tf
  have tfE := fn0_of_function_l (ZF.modelsKP ZE)
    (checked_function ZC ZE e (fn0_function_l (ZF.modelsKP ZC) tf))
  have htE := fn0_of_function_l (ZF.modelsKP ZE)
    (checked_function ZN ZE π (fn0_function_l (ZF.modelsKP ZN) ht))
  have pu := rq_push_image_l ZC ZE e.map e.inj e.full tf push row₁.lifted row₀.lifted row₁.basis row₀.basis
  have square : ProjectionSquare V₁ j₀ j₁ (e.map t) (π.map (h t)) := by
    refine ⟨e.map D₁,row₁.lifted.1.2.1,?_⟩
    intro x xd
    obtain ⟨x,xd₀,rfl⟩ := (e.full D₁ x).mp xd
    obtain ⟨y,yd,xy⟩ := tf.2.1 x xd₀
    exact ⟨e.map y,π.map (h x),π.map (h y),
      (checked_rd_iff ZC ZE e x y t).mp xy,row₁.jread x xd₀,row₀.jread y yd,
      (checked_rd_iff ZN ZE π (h x) (h y) (h t)).mp (elementary_rd ZC ZN h el xy)⟩
  have tdef₀ := elementary_rq_chart ZC ZN h el qdef₀
  have tdef₁ := elementary_rq_chart ZC ZN h el qdef₁
  have hu₀ := elementary_ultra h el u₀
  have hu₁ := elementary_ultra h el u₁
  have hp := elementary_push ZC ZN h el push
  obtain ⟨m,mf,mread,_⟩ := qdef₀.project_l ZC qdef₁ u₀.1 u₁.1 push tf
  obtain ⟨n,nf,nread,_⟩ := tdef₀.project_l ZN tdef₁ hu₀.1 hu₁.1 hp ht
  have liftS z (lift : Rq_lift_value_d D₁ D₀ θ t q₀ q₁ a z) :
      Rq_lift_value_d (e.map D₁) (e.map D₀) (e.map θ) (e.map t) r₀ r₁ (e.map a) (e.map z) := by
    obtain ⟨f,g,fa,gz,cp⟩ := lift
    let ρ : Env M 6 := ⟨fun i => [D₁,D₀,θ,t,f,g].get i,fun _ => t⟩
    have tr := delta0_image_l e.map e.inj e.full (cp0_delta_l (.bound 0 : Term 6) (.bound 1)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ρ
    exact ⟨e.map f,e.map g,row₀.old f a fa,row₁.old g z gz,
      (cp0_sat_l ZE.1 (image_env_l e.map ρ) ..).mp (tr.mp ((cp0_sat_l ZC.1 ρ ..).mpr cp))⟩
  have liftT z' (lift : Rq_lift_value_d (h D₁) (h D₀) (h θ) (h t) (h q₀) (h q₁) a' z') :
      Rq_lift_value_d (π.map (h D₁)) (π.map (h D₀)) (e.map θ) (π.map (h t))
        (π.map (h q₀)) (π.map (h q₁)) (π.map a') (π.map z') := by
    obtain ⟨f,g,fa,gz,cp⟩ := lift
    let ρ : Env N 6 := ⟨fun i => [h D₁,h D₀,h θ,h t,f,g].get i,fun _ => h t⟩
    have tr := delta0_image_l π.map π.inj π.full (cp0_delta_l (.bound 0 : Term 6) (.bound 1)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ρ
    refine ⟨π.map f,π.map g,(checked_rd_iff ZN ZE π f a' (h q₀)).mp fa,
      (checked_rd_iff ZN ZE π g z' (h q₁)).mp gz,?_⟩
    rw [←fixθ]
    exact (cp0_sat_l ZE.1 (image_env_l π.map ρ) ..).mp (tr.mp ((cp0_sat_l ZN.1 ρ ..).mpr cp))
  have align z z' (sz : Rq_lift_value_d D₁ D₀ θ t q₀ q₁ a z)
      (tz : Rq_lift_value_d (h D₁) (h D₀) (h θ) (h t) (h q₀) (h q₁) a' z') :
      e.map z=π.map z' :=
    paired_lift_value_agrees ZE row₀.lifted.1 row₁.lifted.1 row₀.jfunction.1 row₁.jfunction.1
      tfE htE pu square (RestrictedRankChart.ofRq ZE row₀.source) row₀.target
      (RestrictedRankChart.ofRq ZE row₁.source) row₁.target row₀.core row₁.core
      row₀.left row₀.right row₁.left row₁.right (liftS z sz) (ea.symm ▸ liftT z' tz)
  constructor
  · rintro ⟨z,az,bz⟩
    have aa := mf.1.input_mem_of_pairMember ((mread a z).mpr az)
    obtain ⟨z',_,az'⟩ := nf.1.2.2 a' (bnd.mp aa)
    have tz := (nread a' z').mp az'
    exact ⟨z',tz,π.mem.mp (eb ▸ (align z z' az tz) ▸ e.mem.mpr bz)⟩
  · rintro ⟨z',az',bz'⟩
    have aa := nf.1.input_mem_of_pairMember ((nread a' z').mpr az')
    obtain ⟨z,_,az⟩ := mf.1.2.2 a (bnd.mpr aa)
    have sz := (mread a z).mp az
    exact ⟨z,sz,e.mem.mp (eb.symm ▸ (align z z' sz az').symm ▸ π.mem.mpr bz')⟩

#print axioms tower_paired_steps

end Bridge
#print axioms elementary_rq_chart
#print axioms elementary_push
#print axioms elementary_ultra
#print axioms elementary_quad
#print axioms tower_row_bridge
#print axioms TowerRowBridge.rank_identity
end UltimateL.HODSeat.UBScaleSource

