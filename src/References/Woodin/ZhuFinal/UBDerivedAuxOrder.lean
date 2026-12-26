import UBDerivedState
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 2500000

/-- Strengthening means each accepted short condition is dominated
by some accepted longer condition. For original generic prefixes
this entails exact projection, but the positive formulation gives
literal transitivity immediately. -/
def VpAuxLower (ZE : E.Models ZF) (q p : E.Domain) : Prop :=
  ∃ n H m K₀,KPair_d E p n H∧KPair_d E q m K₀∧E.MemberSubset n m∧
    ∀ a,E.mem a H→∃ b,E.mem b K₀∧Fp_le_d (kp_pair_l (ZF.modelsKP ZE)) b a

include ZE in
theorem vp_aux_lower_refl {p n H : E.Domain} (pair : KPair_d E p n H) : VpAuxLower ZE p p :=
  ⟨n,H,n,H,pair,pair,fun _ h=>h,fun a ha=>⟨a,ha,Fp_le_d.refl_l I a⟩⟩

include ZE in
theorem vp_aux_lower_trans {p q r : E.Domain} (qp : VpAuxLower ZE q p) (rq : VpAuxLower ZE r q) : VpAuxLower ZE r p := by
  obtain ⟨n,H,m,K₀,pa,qa,nm,read⟩ := qp
  obtain ⟨m',K',l,L,qb,rb,ml,read'⟩ := rq
  obtain ⟨rfl,rfl⟩ := kpair_injective_l E qa qb
  refine ⟨n,H,l,L,pa,rb,fun i hi=>ml i (nm i hi),fun a ah=>?_⟩
  obtain ⟨b,bK,ba⟩ := read a ah
  obtain ⟨c,cL,cb⟩ := read' b bK
  exact ⟨c,cL,cb.trans_l I ba⟩

include ZW ZE in
theorem vp_aux_order (e : FullMap W E) {ω A P L F B : W.Domain}
    (prod : Fp_product_d ZW ω A P L) (table : W.IsSetFunctionFromTo J F ω B)
    (rows : ∀ n t,Entry_d W n t F→VpPrefixRow ZW ω A n t) :
    ∃ Q T,(∀ p,E.mem p Q↔VpAuxState (e.map ω) (e.map F) p)∧
      (∀ q p,Entry_d E q p T↔E.mem q Q∧E.mem p Q∧VpAuxLower ZE q p)∧Cond_order_d E Q T Q := by
  obtain ⟨D,pow⟩ := ZF.exists_powerSet ZE (e.map P)
  obtain ⟨C,prod'⟩ := ZF.exists_cartesianProduct ZE I (e.map ω) D
  let ρ : Env E 2 := ⟨fun i=>[e.map ω,e.map F].get i,fun _=>e.map ω⟩
  let φ : UnarySchema 2 := {code:=closedₛ vp_aux_state_m (.bound 1) (.bound 2) .newest}
  obtain ⟨Q,qs⟩ := ZF.separation_exists_d ZE φ ρ C
  have qs' p : E.mem p Q↔VpAuxState (e.map ω) (e.map F) p := by
    have sat : φ.denote ρ p↔VpAuxState (e.map ω) (e.map F) p := by
      change Formula.satisfies (ρ.push p) (vp_aux_state_m (.bound 1) (.bound 2) .newest) ↔ _
      exact vp_aux_state_sat_l ZE.1 (ρ.push p) (.bound 1) (.bound 2) .newest
    refine (qs p).trans ⟨fun h=>sat.mp h.2,fun h=>⟨?_,sat.mpr h⟩⟩
    obtain ⟨n,H,C₀,S,hn,pair,stage,hs,gen⟩ := (vp_aux_state_read ZW ZE e prod table rows).mp h
    have cp : W.MemberSubset C₀ P := fun a ac=>(prod.conditions a).mpr ⟨n,hn,(stage.conditions a).mp ac⟩
    exact (prod' p).mpr ⟨e.map n,e.mem.mpr hn,H,(pow H).mpr (fun a ah=>by
      obtain ⟨a',ac,rfl⟩ := (e.full C₀ a).mp (hs a ah)
      exact e.mem.mpr (cp a' ac)),pair⟩
  let ψ : BinarySchema 0 := {code:=closedₛ set[2] ⟪∃ n H m K₀,
    ⌜kpair0_m⌝ₚ(⌜(.bound 0 : Term 2)⌝ₛ,n,H) ∧ ⌜kpair0_m⌝ₚ(⌜(.bound 1 : Term 2)⌝ₛ,m,K₀) ∧
    n ⊆ m ∧ ∀ a ∈ H,∃ b ∈ K₀, ⌜fp_le_m (𝒞:=kpair_convention_l)⌝ₚ(b,a)⟫}
  let η : Env E 0 := ⟨Fin.elim0,fun _=>Q⟩
  have sat q p : ψ.denote η q p↔VpAuxLower ZE q p := by
    simp only [ψ,schema_eval,VpAuxLower,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l ZE.1,Formula.satisfies_subset_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_existsMem_iff,fp_le_sat_l I,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨T,_,tr⟩ := ZF.exists_setRelationOn_of_denote ZE I ψ η Q
  have ord q p := (tr q p).trans (and_congr_right fun _=>and_congr_right fun _=>sat q p)
  refine ⟨Q,T,qs',ord,⟨?_,?_,?_⟩⟩
  · intro p pp
    obtain ⟨n,H,_,_,_,_,_,_,pair,_,_,_,_⟩ := (qs' p).mp pp
    exact (ord p p).mpr ⟨pp,pp,vp_aux_lower_refl ZE pair⟩
  · intro p q r pp qp rp pq qr
    exact (ord p r).mpr ⟨pp,rp,vp_aux_lower_trans ZE ((ord q r).mp qr).2.2 ((ord p q).mp pq).2.2⟩
  · intro p pp pQ
    exact (KP.mem_irrefl_d KE Q ((ord p Q).mp pQ).2.1).elim

include ZW ZE in
theorem vp_aux_lower_of_projection (e : FullMap W E) {n m C H K₀ p q}
    (nm : W.MemberSubset n m) (pa : KPair_d E p (e.map n) H) (qa : KPair_d E q (e.map m) K₀)
    (sub : E.MemberSubset H (e.map C))
    (read : ∀ a,W.mem a C→(E.mem (e.map a) H↔∃ b,E.mem (e.map b) K₀∧Fp_le_d J b a)) : VpAuxLower ZE q p := by
  refine ⟨e.map n,H,e.map m,K₀,pa,qa,(image_subset_iff_l e.map e.inj e.full).mpr nm,fun a ah=>?_⟩
  obtain ⟨a',aC,rfl⟩ := (e.full C a).mp (sub a ah)
  obtain ⟨b,bK,ba⟩ := (read a' aC).mp ah
  exact ⟨e.map b,bK,(vp_fp_le_image ZW ZE e).mp ba⟩

#print axioms vp_aux_order
#print axioms vp_aux_lower_of_projection
end UltimateL.HODSeat.RelativeDegree.Vopenka
