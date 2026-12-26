import UBDerivedLevyBlockMap
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

set_predicate VpDmap / vp_dmap_m (P R Q S F) in W :=
  ⟪(∀ p∈P,∃ x,entry_sat_l(p,x,F)) ∧
    (∀ p x,entry_sat_l(p,x,F)→p∈P∧x∈Q) ∧
    (∀ p x y,entry_sat_l(p,x,F)→entry_sat_l(p,y,F)→Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    (∀ p q x y,entry_sat_l(p,x,F)→entry_sat_l(q,y,F)→entry_sat_l(p,q,R)→entry_sat_l(x,y,S)) ∧
    (∀ p q x y,entry_sat_l(p,x,F)→entry_sat_l(q,y,F)→cmp_sat_l(Q,S,Q,x,y)→cmp_sat_l(P,R,P,p,q)) ∧
    (∀ x∈Q,∃ p y,entry_sat_l(p,y,F)∧entry_sat_l(y,x,S))⟫

include CW in
theorem vp_dmap_iff {P R Q S F:W.Domain} : VpDmap P R Q S F↔Dmap_d P R P Q S Q F := by
  constructor
  · intro h
    refine ⟨fun p hp _=>h.1 p hp,fun p x px=>?_,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun x hx _=>h.2.2.2.2.2 x hx⟩
    obtain ⟨pP,xQ⟩ := h.2.1 p x px
    exact ⟨⟨pP,fun eq=>KP.mem_irrefl_d K P (eq ▸ pP)⟩,xQ,fun eq=>KP.mem_irrefl_d K Q (eq ▸ xQ)⟩
  · intro h
    exact ⟨fun p hp=>h.total p hp (fun eq=>KP.mem_irrefl_d K P (eq ▸ hp)),
      fun p x px=>⟨(h.domain p x px).1.1,(h.domain p x px).2.1⟩,
      h.functional,h.mono,h.compat,fun x hx=>h.dense x hx (fun eq=>KP.mem_irrefl_d K Q (eq ▸ hx))⟩

/-- Genuine bounded intervals, chosen without referring to an external
predecessor operation. The first interval includes 0 and the upper
endpoint is always its own marked collapse coordinate. -/
set_predicate VpLevyInterval / vp_levy_interval_m (A i κ D) in W :=
  ⟪∀ ξ,ξ∈D ↔ (ξ∈κ ∨ Formula.satisfies_extensionalEq_iff_eq(ξ,κ)) ∧
    ∀ j∈i,∀ δ,entry_sat_l(j,δ,A)→δ∈ξ⟫

include CW in
theorem vp_levy_interval_exists {A i κ:W.Domain}
    (inc:∀ j δ,W.mem j i→Entry_d W j δ A→W.mem δ κ) :
    ∃ D a,VpLevyInterval A i κ D∧W.SuccessorOf a κ∧W.mem κ D∧W.MemberSubset D a := by
  obtain ⟨a,sa⟩ := KP.exists_successor K κ
  obtainₛ D,read := ⟪ξ∈a | ∀ j∈i,∀ δ,entry_sat_l(j,δ,A)→δ∈ξ⟫
  have spec ξ : W.mem ξ D↔(W.mem ξ κ∨ξ=κ)∧∀ j,W.mem j i→∀ δ,Entry_d W j δ A→W.mem δ ξ := by
    refine (read ξ).trans (and_congr_left fun _=>(sa ξ).trans (or_congr Iff.rfl ⟨fun h=>Z.1.eq_of_same_members ξ κ h,fun e=>e ▸ fun _=>Iff.rfl⟩))
  exact ⟨D,a,spec,sa,(spec κ).mpr ⟨.inr rfl,fun j ji δ jd=>inc j δ ji jd⟩,fun ξ h=>((read ξ).mp h).1⟩

section
variable {W : Structure.{0}} (I : kpair_convention_l.Interpretation W)
set_predicate VpLevyBlockSpec / vp_levy_block_spec_m (ω D κ B L) in W using I,(Extensional W) :=
  ⟪(∀ p,p∈B↔VpLevyBlockCond(ω,D,κ,p)) ∧
    ∀ p q,entry_sat_l(p,q,L)↔p∈B∧q∈B∧fp_le_sat_l(p,q)⟫

set_predicate VpLevyTableRow / vp_levy_table_row_m (ω A i t) in W using I,(Extensional W) :=
  ⟪∃ κ D B L b F R Γ a₁ a₂ a₃ a₄ a₅,
    entry_sat_l(i,κ,A)∧VpLevyInterval(A,i,κ,D)∧
    KPair_d(t,D,a₁)∧KPair_d(a₁,B,a₂)∧KPair_d(a₂,L,a₃)∧
    KPair_d(a₃,b,a₄)∧KPair_d(a₄,F,a₅)∧KPair_d(a₅,R,Γ)∧
    VpLevyBlockSpec(ω,D,κ,B,L)∧b∈B∧(∀ q∈B,entry_sat_l(q,b,L))∧
    cond_order_sat_l(B,L,B)∧Fseq_space_d(ω,κ,F)∧
    (∀ p q,entry_sat_l(p,q,R)↔p∈F∧q∈F∧q⊆p)∧cond_order_sat_l(F,R,F)∧VpDmap(F,R,B,L,Γ)⟫
end

include CW in
theorem vp_levy_table {ω A A₀:W.Domain} (hw:W.IsOmega ω)
    (af:W.IsSetFunctionFromTo J A ω A₀)
    (big:∀ i κ,Entry_d W i κ A→W.IsUncountableCardinal J ω κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ) :
    ∃ T U,W.IsSetFunctionFromTo J T ω U∧∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t := by
  let ρ : Env W 2 := ⟨fun i=>[ω,A].get i,fun _=>ω⟩
  let φ : BinarySchema 2 := {code:=closedₛ vp_levy_table_row_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have sat i t : φ.denote ρ i t↔VpLevyTableRow J ω A i t := by
    simp only [φ,schema_eval]
    exact vp_levy_table_row_sat_l J Z.1 _ _ _ _ _
  obtain ⟨U,coll⟩ := ZF.collection_exists_d Z φ ρ ω (fun i iw=>by
    obtain ⟨κ,κA,ik⟩ := af.2.2 i iw
    obtain ⟨D,a,hD,sa,κD,bound⟩ := vp_levy_interval_exists CW (A:=A) (i:=i) (κ:=κ) (fun j δ ji jd=>inc j i δ κ ji jd ik)
    obtain ⟨B,L,b,F,R,Γ,block,bB,top,O,fs,ord,OF,map⟩ :=
      vp_levy_block_dense_map CW hw κD (big i κ ik) sa bound
    obtain ⟨a₅,p₅⟩ := J.total R Γ
    obtain ⟨a₄,p₄⟩ := J.total F a₅
    obtain ⟨a₃,p₃⟩ := J.total b a₄
    obtain ⟨a₂,p₂⟩ := J.total L a₃
    obtain ⟨a₁,p₁⟩ := J.total B a₂
    obtain ⟨t,p₀⟩ := J.total D a₁
    exact ⟨t,(sat i t).mpr ⟨κ,D,B,L,b,F,R,Γ,a₁,a₂,a₃,a₄,a₅,ik,hD,p₀,p₁,p₂,p₃,p₄,p₅,
      ⟨block.members,block.order⟩,bB,top,O,fs,ord,OF,(vp_dmap_iff CW).mpr map⟩⟩)
  obtain ⟨T,fn,read⟩ := ZFC.uniformize_formula_l J CW φ ρ (X:=ω) (Y:=U) coll
  exact ⟨T,U,fn,fun i t it=>(sat i t).mp (read i t it)⟩

#print axioms vp_levy_table
end UltimateL.HODSeat.RelativeDegree.Vopenka
