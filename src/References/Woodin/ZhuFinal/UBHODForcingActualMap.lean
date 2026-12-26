import UBHODForcingSupportCollapse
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

theorem hod_support_image {B A : (N).Domain} (supp : Supp_d N B A) : Supp_d M B.val A.val := by
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  intro t ta p pt
  obtain ⟨t',ta',et⟩ := (e.full A t).mp ta
  subst t
  obtain ⟨p',pt',ep⟩ := (e.full t' p).mp pt
  subst p
  obtain ⟨s,b,pair,sa,bb⟩ := supp t' ta' p' pt'
  exact ⟨s.val,b.val,image_kpair_l e.map e.full pair,sa,bb⟩

/-- An evaluation graph on a closed support remains a valid partial
recursive graph on a larger support with exactly the same accepted set. -/
theorem support_eval_extend {B H A C R T Y F : M.Domain}
    (supp : Supp_d M B A) (sub : M.MemberSubset A C)
    (ea : Nv_edges_d H A R) (ec : Nv_edges_d H C T)
    (value : Wc_map_d A R Y F) : Wc_graph_d C T F := by
  refine ⟨value.graph_l.1,fun t x tx => ?_⟩
  have ta := (value.function.bound_l tx).1
  have step := (value.graph_l.2 t x tx).2
  refine ⟨sub t ta,fun b bc bt => ?_,fun y => ?_⟩
  · obtain ⟨_,_,p,pH,bp⟩ := (ec.read b t).mp bt
    have ba := (supp_entry_l M supp ta bp).1
    exact step.1 b ba ((ea.read b t).mpr ⟨ba,ta,p,pH,bp⟩)
  · constructor
    · intro yx
      obtain ⟨b,ba,bt,by'⟩ := (step.2 y).mp yx
      obtain ⟨_,_,p,pH,bp⟩ := (ea.read b t).mp bt
      exact ⟨b,sub b ba,(ec.read b t).mpr ⟨sub b ba,sub t ta,p,pH,bp⟩,by'⟩
    · rintro ⟨b,bc,bt,by'⟩
      obtain ⟨_,_,p,pH,bp⟩ := (ec.read b t).mp bt
      have ba := (supp_entry_l M supp ta bp).1
      exact (step.2 y).mpr ⟨b,ba,(ea.read b t).mpr ⟨ba,ta,p,pH,bp⟩,by'⟩

include Z in
theorem support_eval_coherent {B H A C R T Y Y' F F' t x y : M.Domain}
    (supp : Supp_d M B A) (sub : M.MemberSubset A C)
    (ea : Nv_edges_d H A R) (ec : Nv_edges_d H C T)
    (va : Wc_map_d A R Y F) (vc : Wc_map_d C T Y' F')
    (tx : Rd_entry_d t x F) (ty : Rd_entry_d t y F') : x=y :=
  wc_value_unique_l Z.1 (ZF.separates_l Z) (vc.well_founded_l K)
    ⟨F,support_eval_extend supp sub ea ec va,tx⟩ ⟨F',vc.graph_l,ty⟩

theorem hod_support_union {B A C : (N).Domain} (a : Supp_d N B A) (c : Supp_d N B C) :
    ∃ D : (N).Domain,(N).MemberSubset A D ∧ (N).MemberSubset C D ∧ Supp_d N B D := by
  obtain ⟨P,pp⟩ := KP.exists_pair (ZF.modelsKP W) A C
  obtain ⟨D,du⟩ := KP.exists_union (ZF.modelsKP W) P
  have un t : (N).mem t D ↔ (N).mem t A ∨ (N).mem t C := by
    constructor
    · intro dt
      obtain ⟨a,ap,ta⟩ := (du t).mp dt
      exact ((pp a).mp ap).elim (fun eq => .inl (eq ▸ ta)) (fun eq => .inr (eq ▸ ta))
    · intro dt
      exact dt.elim (fun ta => (du t).mpr ⟨A,(pp A).mpr (.inl rfl),ta⟩)
        (fun tc => (du t).mpr ⟨C,(pp C).mpr (.inr rfl),tc⟩)
  refine ⟨D,fun t h => (un t).mpr (.inl h),fun t h => (un t).mpr (.inr h),?_⟩
  intro t td p pt
  rcases (un t).mp td with ta|tc
  · obtain ⟨s,b,pair,sa,bb⟩ := a t ta p pt
    exact ⟨s,b,pair,(un s).mpr (.inl sa),bb⟩
  · obtain ⟨s,b,pair,sc,bb⟩ := c t tc p pt
    exact ⟨s,b,pair,(un s).mpr (.inr sc),bb⟩

/-- All true actual support evaluations of one HOD name. -/
noncomputable def HodVal (B : (N).Domain) (H : M.Domain) (t : (N).Domain) (a : M.Domain) : Prop :=
  ∃ A : (N).Domain,(N).mem t A ∧ Supp_d N B A ∧
    ∃ E Y F,Nv_edges_d H A.val E ∧ Wc_map_d A.val E Y F ∧ Rd_entry_d t.val a F

theorem hod_val_total {B t : (N).Domain} {H : M.Domain} (name : Name_d N B t) :
    ∃ a,HodVal Z S B H t a := by
  obtain ⟨A,ta,supp⟩ := name
  obtain ⟨E,Y,F,edges,value⟩ := nv_eval_exists_l Z H A.val
  obtain ⟨a,_,ta'⟩ := value.function.2.1 t.val ta
  exact ⟨a,A,ta,supp,E,Y,F,edges,value,ta'⟩

theorem hod_val_compare {B R z t s : (N).Domain} {H a b : M.Domain}
    (order : Cond_order_d N B R z) (generic : Generic_d N B R z (fun p => M.mem p.val H))
    (Hsub : M.MemberSubset H B.val)
    (va : HodVal Z S B H t a) (vb : HodVal Z S B H s b)
    {x y} (tx : Qval_d N B R z (fun p => M.mem p.val H) t x)
    (sy : Qval_d N B R z (fun p => M.mem p.val H) s y) :
    (a=b ↔ x=y) ∧ (M.mem a b ↔ (extension_l N W B R z (fun p => M.mem p.val H)).mem x y) := by
  obtain ⟨A,ta,sa,E,Y,F,ea,aa,tf⟩ := va
  obtain ⟨C,sc,ss,E',Y',F',ec,bb,sf⟩ := vb
  obtain ⟨D,ad,cd,sd⟩ := hod_support_union Z S sa ss
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  have ad' : M.MemberSubset A.val D.val := fun x xa => by
    obtain ⟨u,ua,eq⟩ := (e.full A x).mp xa
    exact eq ▸ ad u ua
  have cd' : M.MemberSubset C.val D.val := fun x xc => by
    obtain ⟨u,uc,eq⟩ := (e.full C x).mp xc
    exact eq ▸ cd u uc
  obtain ⟨L,V,Kf,ed,value,kernel,member⟩ := hod_support_actual_values Z S order generic sd Hsub
  obtain ⟨a',_,ta'⟩ := value.function.2.1 t.val (ad t ta)
  obtain ⟨b',_,sb'⟩ := value.function.2.1 s.val (cd s sc)
  have eqa : a=a' := support_eval_coherent Z (hod_support_image Z S sa) ad' ea ed aa value tf ta'
  have eqb : b=b' := support_eval_coherent Z (hod_support_image Z S ss) cd' ec ed bb value sf sb'
  exact ⟨eqa ▸ eqb ▸ kernel t s x y a' b' tx sy ta' sb',
    eqa ▸ eqb ▸ member t s x y a' b' tx sy ta' sb'⟩

/-- The actual forcing extension of an arbitrary genuine HOD[S] class
ground admits a full literal value map into the ambient set universe.
Only internal wellfoundedness of each name support was used. -/
theorem hod_forcing_full_map {B R z : (N).Domain} {H : M.Domain}
    (order : Cond_order_d N B R z) (generic : Generic_d N B R z (fun p => M.mem p.val H))
    (Hsub : M.MemberSubset H B.val) :
    let E := extension_l N W B R z (fun p => M.mem p.val H)
    ∃ j : FullMap E M,∀ t x a,Qval_d N B R z (fun p => M.mem p.val H) t x →
      HodVal Z S B H t a → j.map x=a := by
  intro E
  let G : (N).Domain → Prop := fun p => M.mem p.val H
  have total (x : E.Domain) : ∃ a,∃ t,Qval_d N B R z G t x ∧ HodVal Z S B H t a := by
    obtain ⟨t,nt,tx⟩ := value_name_l x
    obtain ⟨a,va⟩ := hod_val_total Z S (H:=H) nt
    exact ⟨a,t,tx,va⟩
  obtain ⟨j,values⟩ := Classical.axiomOfChoice total
  have read t x a (tx : Qval_d N B R z G t x) (va : HodVal Z S B H t a) : j x=a := by
    obtain ⟨s,sx,vs⟩ := values x
    exact (hod_val_compare Z S order generic Hsub vs va sx tx).1.mpr rfl
  have inj : Function.Injective j := by
    intro x y eq
    obtain ⟨t,tx,vt⟩ := values x
    obtain ⟨s,sy,vs⟩ := values y
    exact (hod_val_compare Z S order generic Hsub vt vs tx sy).1.mp eq
  have mem x y : M.mem (j x) (j y) ↔ E.mem x y := by
    obtain ⟨t,tx,vt⟩ := values x
    obtain ⟨s,sy,vs⟩ := values y
    exact (hod_val_compare Z S order generic Hsub vt vs tx sy).2
  have full x y : M.mem y (j x) ↔ ∃ v,E.mem v x ∧ j v=y := by
    constructor
    · intro yx
      obtain ⟨t,tx,A,ta,supp,E',Y,F,edges,ev,tf⟩ := values x
      obtain ⟨u,ua,ut,uy⟩ := ((ev.graph_l.2 _ _ tf).2.2 y).mp yx
      let u₀ : (N).Domain := ⟨u,ha_trans_l A.property ua⟩
      obtain ⟨v,uv⟩ := name_value_l (M:=N) (B:=B) (R:=R) (z:=z) (U:=G) (t:=u₀) ⟨A,ua,supp⟩
      have eq := read u₀ v y uv ⟨A,ua,supp,E',Y,F,edges,ev,uy⟩
      exact ⟨v,(mem v x).mp (eq.symm ▸ yx),eq⟩
    · rintro ⟨v,vx,rfl⟩
      exact (mem v x).mpr vx
  exact ⟨⟨j,inj,full⟩,read⟩

#print axioms hod_val_compare
#print axioms hod_forcing_full_map
end UltimateL.HODSeat.RelativeDegree.Vopenka
