import UBDerivedLevyPartition
import YesMetaZFC.SetTheory.Card.FiniteImage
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

section
variable {W : Structure.{0}} (I : kpair_convention_l.Interpretation W)
set_predicate VpFiniteUnion / vp_finite_union_m (ω A) in W using I,(Extensional W) :=
  ⟪(∀ x∈A,Finite_d(ω,x))→
    ∀ U, (∀ x,x∈U↔∃ y∈A,x∈y)→Finite_d(ω,U)⟫
end

include CW in
theorem vp_finite_family_union {ω A U:W.Domain} (hw:W.IsOmega ω)
    (fin:Finite_d J ω A) (members:∀ x,W.mem x A→Finite_d J ω x) (un:W.IsUnionOf U A) :
    Finite_d J ω U := by
  let ρ : Env W 1 := ⟨fun _=>ω,fun _=>ω⟩
  let φ : UnarySchema 1 := {code:=closedₛ vp_finite_union_m (.bound 1) .newest}
  have sat A : φ.denote ρ A↔VpFiniteUnion J ω A := by
    simp only [φ,schema_eval]
    exact vp_finite_union_sat_l J Z.1 _ _ _
  have induction := ZF.finite_ind_l J Z hw φ ρ (fun E he=>(sat E).mpr (fun _ R Rr=>
    ZF.finite_empty_l J Z hw (fun x hx=>by obtain ⟨y,yE,xy⟩ := (Rr x).mp hx; exact (he y yE).elim)))
    (fun A a B af ih ins=>(sat B).mpr (fun bfs U ur=>by
      obtain ⟨V,vr⟩ := KP.exists_union K A
      have vf := (sat A).mp ih (fun x xA=>bfs x ((ins x).mpr (.inl xA))) V vr
      have af := bfs a ((ins a).mpr (.inr rfl))
      exact ZF.finite_union_l J Z hw vf af (fun x=>(ur x).trans ⟨fun ⟨y,yB,xy⟩=>
        ((ins y).mp yB).elim (fun yA=>.inl ((vr x).mpr ⟨y,yA,xy⟩)) (fun e=>.inr (e ▸ xy)),
        fun h=>h.elim (fun xV=>by obtain ⟨y,yA,xy⟩ := (vr x).mp xV; exact ⟨y,(ins y).mpr (.inl yA),xy⟩)
          (fun xa=>⟨a,(ins a).mpr (.inr rfl),xa⟩)⟩)))
  exact (sat A).mp (induction A fin) members U un

section
variable {W : Structure.{0}} (I : kpair_convention_l.Interpretation W)
set_predicate VpFlatCond / vp_flat_cond_m (ω lam p) in W using I,(Extensional W) :=
  ⟪Formula.satisfies_isFunction_iff(p)∧Finite_d(ω,p)∧
    ∀ ξ s,entry_sat_l(ξ,s,p)→ξ∈lam∧∃ n∈ω,Formula.satisfies_isFunctionFromTo_iff(s,n,ξ)⟫
end

structure VpFlatLevy (ω lam Q S:W.Domain) : Prop where
  members : ∀ p,W.mem p Q↔VpFlatCond J ω lam p
  order : ∀ p q,Entry_d W p q S↔W.mem p Q∧W.mem q Q∧Fp_le_d J p q

include CW in
theorem vp_flat_exists {ω lam:W.Domain} (hw:W.IsOmega ω) (ol:W.IsOrdinal lam) :
    ∃ Q S,VpFlatLevy CW ω lam Q S := by
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J Z hw lam
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct Z J lam F
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet Z X
  let ρ : Env W 2 := ⟨fun i=>[ω,lam].get i,fun _=>lam⟩
  let φ : UnarySchema 2 := {code:=closedₛ vp_flat_cond_m (.bound 1) (.bound 2) .newest}
  have sat p : φ.denote ρ p↔VpFlatCond J ω lam p := by
    simp only [φ,schema_eval]; exact vp_flat_cond_sat_l J Z.1 _ _ _ _
  obtain ⟨Q,qr⟩ := ZF.separation_exists_d Z φ ρ Y
  have read p : W.mem p Q↔VpFlatCond J ω lam p := by
    refine (qr p).trans ⟨fun h=>(sat p).mp h.2,fun h=>⟨(pow p).mpr ?_,(sat p).mpr h⟩⟩
    intro a ap
    obtain ⟨i,s,pair⟩ := h.1.1 a ap
    obtain ⟨il,n,nw,fn⟩ := h.2.2 i s ⟨a,pair,ap⟩
    have sF := (fs s).mpr ⟨n,nw,fn.1,fn.2.1,fun j jn=>by
      obtain ⟨v,vi,jv⟩ := fn.2.2 j jn
      exact ⟨v,ol.transitive i il v vi,jv⟩⟩
    exact (prod a).mpr ⟨i,il,s,sF,pair⟩
  let η : Env W 0 := ⟨Fin.elim0,fun _=>lam⟩
  let ψ : BinarySchema 0 := {code:=closedₛ fp_le_m (𝒞:=kpair_convention_l) (.bound 1) .newest}
  obtain ⟨S,_,sr⟩ := ZF.exists_setRelationOn_of_denote Z J ψ η Q
  have sat' p q : ψ.denote η p q↔Fp_le_d J p q := by simp only [ψ,schema_eval]; exact fp_le_sat_l J _ _ _
  exact ⟨Q,S,⟨read,fun p q=>(sr p q).trans (and_congr_right fun _=>and_congr_right fun _=>sat' p q)⟩⟩

include CW in
theorem vp_flat_order {ω lam Q S:W.Domain} (flat:VpFlatLevy CW ω lam Q S) : Cond_order_d W Q S Q :=
  ⟨fun p hp=>(flat.order p p).mpr ⟨hp,hp,Fp_le_d.refl_l J p⟩,
    fun p q r hp _hq hr pq qr=>(flat.order p r).mpr ⟨hp,hr,((flat.order p q).mp pq).2.2.trans_l J ((flat.order q r).mp qr).2.2⟩,
    fun p _hp h=>(KP.mem_irrefl_d K Q ((flat.order p Q).mp h).2.1).elim⟩

set_predicate VpFlatten / vp_flatten_m (p q) in W :=
  ⟪∀ a,a∈q↔∃ i t,entry_sat_l(i,t,p)∧a∈t⟫

include CW in
theorem vp_flatten_entry {p q ξ s:W.Domain} (h:VpFlatten p q) :
    Entry_d W ξ s q↔∃ i t,Entry_d W i t p∧Entry_d W ξ s t := by
  -- Keep the existing public parameter for compatibility.
  have _ := CW
  constructor
  · rintro ⟨a,pair,aq⟩
    obtain ⟨i,t,it,aT⟩ := (h a).mp aq
    exact ⟨i,t,it,a,pair,aT⟩
  · rintro ⟨i,t,it,a,pair,aT⟩
    exact ⟨a,pair,(h a).mpr ⟨i,t,it,aT⟩⟩

#print axioms vp_finite_family_union
#print axioms vp_flat_exists
end UltimateL.HODSeat.RelativeDegree.Vopenka
