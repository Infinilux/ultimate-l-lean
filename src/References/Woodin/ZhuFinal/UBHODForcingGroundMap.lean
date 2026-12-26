import UBHODForcingActualMap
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

/-- Check names evaluate to the original literal set, by internal
membership induction on the actual check graph, not external Acc. -/
theorem hod_check_value {B b a t : (N).Domain} {H y : M.Domain}
    (hb : M.mem b.val H) (ck : Check_d N b a t) (va : HodVal Z S B H t y) :
    y=a.val := by
  obtain ⟨A,ta,supp,E,Y,F,edges,ev,tf⟩ := va
  obtain ⟨G,graph,ag⟩ := ck
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  have entry (a b c : (N).Domain) := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 a b c
  let ρ : Env M 2 := ⟨fun i => [G.val,F].get i,fun _ => F⟩
  let φ : UnarySchema 2 := ⟨closedₛ .forallE (.forallE (.imp
      (rd_entry0_m (.bound 2) (.bound 1) (.bound 3)) (.imp
      (rd_entry0_m (.bound 1) .newest (.bound 4))
      (Formula.extensionalEq .newest (.bound 2)))))⟩
  have read a : φ.denote ρ a ↔ ∀ t x,Rd_entry_d a t G.val → Rd_entry_d t x F → x=a := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have recover a (ih : ∀ y,M.mem y a → φ.denote ρ y) : φ.denote ρ a := by
    apply (read a).mpr
    intro t x ag tx
    obtain ⟨a₀,t₀,ag₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full ag
    have step := graph.2 _ _ ag₀
    apply Z.1.eq_of_same_members x a₀.val
    intro v
    constructor
    · intro vx
      obtain ⟨s,sa,st,sv⟩ := ((ev.graph_l.2 _ _ tx).2.2 v).mp vx
      obtain ⟨_,_,p,pH,sp⟩ := (edges.read s t₀.val).mp st
      obtain ⟨s₀,p₀,sp₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full sp
      obtain ⟨pair,hp,hpt⟩ := sp₀
      obtain ⟨r,s',ra,rs,hp'⟩ := (step.2 pair).mp hpt
      obtain ⟨eq,_⟩ := kpair_injective_l N hp hp'
      subst s'
      have eqv := (read r.val).mp (ih r.val (show M.mem r.val a₀.val from ra))
        s₀.val v ((entry r s₀ G).mp rs) sv
      exact eqv.symm ▸ ra
    · intro va
      obtain ⟨r,ra,rfl⟩ := (e.full a₀ v).mp va
      obtain ⟨s,rs⟩ := step.1 r ra
      obtain ⟨pair,sp⟩ := I.total s b
      have sp₀ : Entry_d N s b t₀ := ⟨pair,sp,(step.2 pair).mpr ⟨r,s,ra,rs,sp⟩⟩
      have tA : (N).mem t₀ A := (ev.function.bound_l tx).1
      have sa := (supp_entry_l N supp tA sp₀).1
      obtain ⟨v,_,sv⟩ := ev.function.2.1 s.val sa
      have eqv := (read r.val).mp (ih r.val (show M.mem r.val a₀.val from ra))
        s.val v ((entry r s G).mp rs) sv
      exact ((ev.graph_l.2 _ _ tx).2.2 r.val).mpr ⟨s.val,sa,
        (edges.read _ _).mpr ⟨sa,tA,b.val,hb,(entry s b t₀).mp sp₀⟩,eqv ▸ sv⟩
  have ind := ZF.mem_ind_l M Z J φ ρ recover
  exact (read a.val).mp (ind a.val) t.val y ((entry a t G).mp ag) tf

/-- The full actual extension map is the identity on all original
ground sets, as witnessed by original check names. -/
theorem hod_forcing_ground_map {B R z : (N).Domain} {H : M.Domain}
    (order : Cond_order_d N B R z) (generic : Generic_d N B R z (fun p => M.mem p.val H))
    (Hsub : M.MemberSubset H B.val) :
    let E := extension_l N W B R z (fun p => M.mem p.val H)
    ∃ j : FullMap E M,
      (∀ t x a,Qval_d N B R z (fun p => M.mem p.val H) t x → HodVal Z S B H t a → j.map x=a) ∧
      ∀ a x,Gval_d N B R z (fun p => M.mem p.val H) a x → j.map x=a.val := by
  intro E
  let G : (N).Domain → Prop := fun p => M.mem p.val H
  obtain ⟨j,read⟩ := hod_forcing_full_map Z S order generic Hsub
  refine ⟨j,read,?_⟩
  intro a x ax
  obtain ⟨b,t,hb,ct,tx⟩ := ax
  obtain ⟨y,ty⟩ := hod_val_total Z S (H:=H) (qval_name_l tx)
  exact (read t x y tx ty).trans (hod_check_value Z S hb ct ty)

#print axioms hod_check_value
#print axioms hod_forcing_ground_map
end UltimateL.HODSeat.RelativeDegree.Vopenka
