import UltimateL_WoodinGHLarsonClosedCHStage
import YesMetaZFC.SetTheory.Card.CountablePair

/-! Recover the first actual generic filter from its full union graph. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing

universe u
variable {N M : Structure.{u}}

set_predicate gh_collapse_conflict_d / gh_collapse_conflict_m (p q) in N :=
  ⟪∃ x y z, entry_sat_l(x, y, p) ∧ entry_sat_l(x, z, q) ∧ ¬ y = z⟫

set_predicate gh_collapse_decide_d / gh_collapse_decide_m (p q) in N :=
  ⟪p ⊆ q ∨ gh_collapse_conflict_sat_l(p,q)⟫

theorem gh_larson_collapse_generic_read (C : N.Models ZFC) (Z : M.Models ZF)
    (e : FullMap N M) {w A Ω B L : N.Domain}
    (data : GhLarsonClosedCH C w A Ω B L)
    {G : N.Domain → Prop} (g : Generic_d N B L B G) {F : M.Domain}
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F (e.map Ω) (e.map A))
    (entry : ∀ x a, Entry_d M x a F ↔ ∃ p, G p ∧
      ∃ i y, Entry_d N i y p ∧ e.map i = x ∧ e.map y = a) :
    ∀ p, G p ↔ N.mem p B ∧ M.MemberSubset (e.map p) F := by
  let W := ZFC.models_zf_l C
  let K := ZF.modelsKP W
  let J := kp_pair_l K
  have em := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) Z.1
  have edgeIn {p i a} (gp : G p) (ia : Entry_d N i a p) : Entry_d M (e.map i) (e.map a) F :=
    (entry _ _).mpr ⟨p,gp,i,a,ia,rfl,rfl⟩
  have compat {p r} (pb : N.mem p B) (rb : N.mem r B)
      (nc : ¬ gh_collapse_conflict_d p r) : ∃ q, N.mem q B ∧ N.MemberSubset p q ∧ N.MemberSubset r q := by
    have hp := (data.conditions p).mp pb
    have hr := (data.conditions r).mp rb
    obtainₛ U,un := ⟪p ∪ r⟫
    have uc : Coll_d J w Ω A U := by
      refine ⟨⟨fun a au => ((un a).mp au).elim (hp.1.1 a) (hr.1.1 a),?_⟩, ?_,
        ZF.countable_union_two_l J W data.omega hp.2.2 hr.2.2 un⟩
      · rintro i y z ⟨s,si,su⟩ ⟨t,ti,tu⟩
        rcases (un s).mp su with sp | sr <;> rcases (un t).mp tu with tp | tr
        · exact hp.1.2 i y z ⟨s,si,sp⟩ ⟨t,ti,tp⟩
        · exact Classical.byContradiction (fun n => nc ⟨i,y,z,⟨s,si,sp⟩,⟨t,ti,tr⟩,fun h => n (W.1.eq_of_same_members y z h)⟩)
        · exact Classical.byContradiction (fun n => nc ⟨i,z,y,⟨t,ti,tp⟩,⟨s,si,sr⟩,fun eq => n (W.1.eq_of_same_members z y eq).symm⟩)
        · exact hr.1.2 i y z ⟨s,si,sr⟩ ⟨t,ti,tr⟩
      · rintro i a ⟨t,ti,tu⟩
        exact ((un t).mp tu).elim (fun h => hp.2.1 i a ⟨t,ti,h⟩) (fun h => hr.2.1 i a ⟨t,ti,h⟩)
    exact ⟨U,(data.conditions U).mpr uc,fun a ha => (un a).mpr (Or.inl ha),
      fun a ha => (un a).mpr (Or.inr ha)⟩
  intro p
  constructor
  · intro gp
    have pb := (g.proper p gp).1
    refine ⟨pb,fun y yp => ?_⟩
    obtain ⟨a,ap,rfl⟩ := (e.full p y).mp yp
    obtain ⟨i,t,it⟩ := ((data.conditions p).mp pb).1.1 a ap
    obtain ⟨b,pair,bf⟩ := edgeIn gp ⟨a,it,ap⟩
    exact (kpair_unique_l M Z.1 pair (image_kpair_l e.map e.full it)) ▸ bf
  · rintro ⟨pb,sub⟩
    obtain ⟨r,gr⟩ := g.inhabited
    have cut : Defined_d N (fun q => gh_collapse_decide_d p q) := by
      refine ⟨1,⟨closedₛ gh_collapse_decide_m (.bound 1) .newest⟩,
        ⟨fun _ => p,fun _ => p⟩,fun q => ?_⟩
      exact readₛ gh_collapse_decide_sat_l W.1 _ _ _
    obtain ⟨q,gq,choice⟩ := generic_pick_l W g cut gr (fun t tr => by
      by_cases c : gh_collapse_conflict_d p t
      · exact ⟨t,below_refl_l data.order tr.1 tr.2.1,Or.inr c⟩
      · obtain ⟨v,vb,pv,tv⟩ := compat pb tr.1 c
        exact ⟨v,⟨vb,fun e => KP.mem_irrefl_d K B (e ▸ vb),
          (data.orderGraph v t).mpr ⟨vb,tr.1,tv⟩⟩,Or.inl pv⟩)
    rcases choice with pq | ⟨i,a,b,ia,ib,ne⟩
    · exact g.upward q p gq pb ((data.orderGraph q p).mpr ⟨(g.proper q gq).1,pb,pq⟩)
    · obtain ⟨r,rc,rp⟩ := ia
      have ea : Entry_d M (e.map i) (e.map a) F :=
        ⟨e.map r,image_kpair_l e.map e.full rc,sub (e.map r) ((image_member_l e.map e.inj e.full).mpr rp)⟩
      have eq := e.inj (fn.1.2 _ _ _ ea (edgeIn gq ib))
      exact False.elim (ne (eq ▸ fun _ => Iff.rfl))

#print axioms gh_larson_collapse_generic_read
end UltimateL.Intro.RankMarker
