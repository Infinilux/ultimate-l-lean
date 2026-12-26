import UBHODForcingQuotient
import YesMetaZFC.Model.Forcing.Names.ActualValuation
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF) (S : M.Domain)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "N" => hb_model_l Z S
local_alias "W" => hb_model_zf_l Z S
set_option maxHeartbeats 2000000

theorem hod_support_quot_wf {B R z A : (N).Domain} {G0 F Q L : M.Domain}
    (order : Cond_order_d N B R z) (generic : Generic_d N B R z (fun p => M.mem p.val G0))
    (supp : Supp_d N B A) (code : HodSupportQuot Z S B R z A G0 F Q L) :
    Wf_rel_d Q L := by
  let G : (N).Domain → Prop := fun p => M.mem p.val G0
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  intro D sub ⟨a,ha⟩
  obtainₛ U,pre := ⟪t ∈ A.val | ∃ b ∈ D,rd_entry0_sat_l(t,b,F)⟫
  obtain ⟨t,ta⟩ := code.onto a (sub a ha)
  obtain ⟨t,ht,minimal⟩ := entry_min_l Z ⟨t,(pre t).mpr ⟨(code.function.bound_l ta).1,a,ha,ta⟩⟩
  obtain ⟨htA,a,ha,ta⟩ := (pre t).mp ht
  let t₀ : (N).Domain := ⟨t,ha_trans_l A.property htA⟩
  obtain ⟨x,tx⟩ := name_value_l (M:=N) (B:=B) (R:=R) (z:=z) (U:=G) (t:=t₀) ⟨A,htA,supp⟩
  refine ⟨a,ha,fun b hb ba => ?_⟩
  obtain ⟨s,sb⟩ := code.onto b (sub b hb)
  let s₀ : (N).Domain := ⟨s,ha_trans_l A.property (code.function.bound_l sb).1⟩
  obtain ⟨y,sy⟩ := name_value_l (M:=N) (B:=B) (R:=R) (z:=z) (U:=G) (t:=s₀)
    ⟨A,(code.function.bound_l sb).1,supp⟩
  have yx := (code.member s₀ t₀ y x b a sy tx sb ta).mp ba
  obtain ⟨u,p,up,_,uy⟩ := (qval_mem_l order W generic tx).mp yx
  have ua := (supp_entry_l N supp (show (N).mem t₀ A from htA) up).1
  obtain ⟨d,_,ud⟩ := code.function.2.1 u.val ua
  have eq : d=b := (code.kernel u s₀ y y d b uy sy ud sb).mpr rfl
  exact minimal u.val p.val ((image_entry_iff_l e.map e.inj e.full
    (KP.exists_pair (ZF.modelsKP W)) Z.1 u p t₀).mp up) ((pre u.val).mpr ⟨ua,b,hb,eq ▸ ud⟩)

theorem hod_support_quot_ext {B R z A : (N).Domain} {G0 F Q L : M.Domain}
    (order : Cond_order_d N B R z) (generic : Generic_d N B R z (fun p => M.mem p.val G0))
    (supp : Supp_d N B A) (code : HodSupportQuot Z S B R z A G0 F Q L) :
    Wc_ext_d Q L := by
  let G : (N).Domain → Prop := fun p => M.mem p.val G0
  intro a ha b hb same
  obtain ⟨s,sa⟩ := code.onto a ha
  obtain ⟨t,tb⟩ := code.onto b hb
  let s₀ : (N).Domain := ⟨s,ha_trans_l A.property (code.function.bound_l sa).1⟩
  let t₀ : (N).Domain := ⟨t,ha_trans_l A.property (code.function.bound_l tb).1⟩
  obtain ⟨x,sx⟩ := name_value_l (M:=N) (B:=B) (R:=R) (z:=z) (U:=G) (t:=s₀)
    ⟨A,(code.function.bound_l sa).1,supp⟩
  obtain ⟨y,ty⟩ := name_value_l (M:=N) (B:=B) (R:=R) (z:=z) (U:=G) (t:=t₀)
    ⟨A,(code.function.bound_l tb).1,supp⟩
  apply (code.kernel s₀ t₀ x y a b sx ty sa tb).mpr
  apply (extension_ext_l order W generic).eq_of_same_members
  intro w
  constructor
  · intro wx
    obtain ⟨u,p,up,_,uw⟩ := (qval_mem_l order W generic sx).mp wx
    have ua := (supp_entry_l N supp (show (N).mem s₀ A from (code.function.bound_l sa).1) up).1
    obtain ⟨d,hd,ud⟩ := code.function.2.1 u.val ua
    exact (code.member u t₀ w y d b uw ty ud tb).mp ((same d hd).mp
      ((code.member u s₀ w x d a uw sx ud sa).mpr wx))
  · intro wy
    obtain ⟨u,p,up,_,uw⟩ := (qval_mem_l order W generic ty).mp wy
    have ua := (supp_entry_l N supp (show (N).mem t₀ A from (code.function.bound_l tb).1) up).1
    obtain ⟨d,hd,ud⟩ := code.function.2.1 u.val ua
    exact (code.member u s₀ w x d a uw sx ud sa).mp ((same d hd).mpr
      ((code.member u t₀ w y d b uw ty ud tb).mpr wy))

/-- For the genuine actual accepted set, the support value graph
computed by internal Foundation agrees exactly with quotient equality
and membership. No external well-foundedness hypothesis. -/
theorem hod_support_actual_values {B R z A : (N).Domain} {G0 : M.Domain}
    (order : Cond_order_d N B R z) (generic : Generic_d N B R z (fun p => M.mem p.val G0))
    (supp : Supp_d N B A) (Gsub : M.MemberSubset G0 B.val) :
    ∃ E Y F,Nv_edges_d G0 A.val E ∧ Wc_map_d A.val E Y F ∧
      (∀ s t x y a b,Qval_d N B R z (fun p => M.mem p.val G0) s x →
        Qval_d N B R z (fun p => M.mem p.val G0) t y →
        Rd_entry_d s.val a F → Rd_entry_d t.val b F → (a=b ↔ x=y)) ∧
      (∀ s t x y a b,Qval_d N B R z (fun p => M.mem p.val G0) s x →
        Qval_d N B R z (fun p => M.mem p.val G0) t y →
        Rd_entry_d s.val a F → Rd_entry_d t.val b F →
        (M.mem a b ↔ (extension_l N W B R z (fun p => M.mem p.val G0)).mem x y)) := by
  let G : (N).Domain → Prop := fun p => M.mem p.val G0
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  have entry (a b c : (N).Domain) := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 a b c
  obtain ⟨Qf,Q,L,code⟩ := hod_support_quotient Z S order generic supp Gsub
  obtain ⟨Y,k,tr,graph,kb,rel⟩ := wc_iso_l K (ZF.separates_l Z)
    (hod_support_quot_wf Z S order generic supp code) (hod_support_quot_ext Z S order generic supp code)
  obtain ⟨F,ff,compose⟩ := ZF.exists_compositionFunction Z J (fn0_function_l K code.function) kb.1.1
  have eq (s t : (N).Domain) {x y a b} (sx : Qval_d N B R z G s x) (ty : Qval_d N B R z G t y)
      (sa : Rd_entry_d s.val a F) (tb : Rd_entry_d t.val b F) : a=b ↔ x=y := by
    obtain ⟨_,p,sp,pa⟩ := (compose s.val a).mp sa
    obtain ⟨_,q,tq,qb⟩ := (compose t.val b).mp tb
    exact ⟨fun ab => (code.kernel s t x y p q sx ty sp tq).mp (kb.1.2 p q b (ab ▸ pa) qb),
      fun xy => kb.1.1.1.2 p a b pa ((code.kernel s t x y p q sx ty sp tq).mpr xy |>.symm ▸ qb)⟩
  have mem (s t : (N).Domain) {x y a b} (sx : Qval_d N B R z G s x) (ty : Qval_d N B R z G t y)
      (sa : Rd_entry_d s.val a F) (tb : Rd_entry_d t.val b F) :
      M.mem a b ↔ (extension_l N W B R z G).mem x y := by
    obtain ⟨_,p,sp,pa⟩ := (compose s.val a).mp sa
    obtain ⟨_,q,tq,qb⟩ := (compose t.val b).mp tb
    exact (rel p q a b pa qb).symm.trans (code.member s t x y p q sx ty sp tq)
  have onto y (hy : M.mem y Y) : ∃ s,M.mem s A.val ∧ Rd_entry_d s y F := by
    obtain ⟨q,qq,qy⟩ := kb.2 y hy
    obtain ⟨s,sq⟩ := code.onto q qq
    have sa := (code.function.bound_l sq).1
    exact ⟨s,sa,(compose s y).mpr ⟨sa,q,sq,qy⟩⟩
  obtain ⟨E,Y',F',edges,eval⟩ := nv_eval_exists_l Z G0 A.val
  refine ⟨E,Y,F,edges,⟨tr,fn0_of_function_l K ff,onto,?_⟩,
    fun s t x y a b => eq s t,fun s t x y a b => mem s t⟩
  intro t ta a aY tf v vY
  let t₀ : (N).Domain := ⟨t,ha_trans_l A.property ta⟩
  obtain ⟨x,tx⟩ := name_value_l (M:=N) (B:=B) (R:=R) (z:=z) (U:=G) (t:=t₀) ⟨A,ta,supp⟩
  constructor
  · intro va
    obtain ⟨s,sa,sf⟩ := onto v vY
    let s₀ : (N).Domain := ⟨s,ha_trans_l A.property sa⟩
    obtain ⟨y,sy⟩ := name_value_l (M:=N) (B:=B) (R:=R) (z:=z) (U:=G) (t:=s₀) ⟨A,sa,supp⟩
    have yx := (mem s₀ t₀ sy tx sf tf).mp va
    obtain ⟨u,p,up,pG,uy⟩ := (qval_mem_l order W generic tx).mp yx
    have ua := (supp_entry_l N supp (show (N).mem t₀ A from ta) up).1
    obtain ⟨v',_,uv⟩ := ff.2.2 u.val ua
    have eqv := (eq u s₀ uy sy uv sf).mpr rfl
    exact ⟨u.val,ua,(edges.read u.val t).mpr ⟨ua,ta,p.val,pG,(entry u p t₀).mp up⟩,eqv ▸ uv⟩
  · rintro ⟨s,sa,st,sf⟩
    obtain ⟨_,_,p,pG,sp⟩ := (edges.read s t).mp st
    let s₀ : (N).Domain := ⟨s,ha_trans_l A.property sa⟩
    let p₀ : (N).Domain := ⟨p,ha_trans_l B.property (Gsub p pG)⟩
    obtain ⟨y,sy⟩ := name_value_l (M:=N) (B:=B) (R:=R) (z:=z) (U:=G) (t:=s₀) ⟨A,sa,supp⟩
    exact (mem s₀ t₀ sy tx sf tf).mpr ((qval_mem_l order W generic tx).mpr ⟨s₀,p₀,(entry s₀ p₀ t₀).mpr sp,pG,sy⟩)

#print axioms hod_support_quot_wf
#print axioms hod_support_quot_ext
#print axioms hod_support_actual_values
end UltimateL.HODSeat.RelativeDegree.Vopenka
