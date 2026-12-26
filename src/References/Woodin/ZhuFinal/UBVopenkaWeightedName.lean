import UBHODForcingGroundMap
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

/-- Weighted check names from an actual coded relation. This constructor
does not use genericity, external wellfoundedness, or an actual
generic-to-real identification as an assumption. -/
theorem weighted_relation_name {N : Structure.{0}} (W : N.Models ZF) {B b C R : N.Domain}
    (hb : N.mem b B)
    (typed : ∀ p,N.mem p R → ∃ q k,N.mem q B ∧ N.mem k C ∧ KPair_d N p q k) :
    ∃ τ,Name_d N B τ ∧
      ∀ s q,Entry_d N s q τ ↔ ∃ k,Entry_d N q k R ∧ Check_d N b k s := by
  let K := ZF.modelsKP W
  let I := kp_pair_l K
  obtain ⟨t,ck,nt,_⟩ := zf_check_l N W hb C
  obtain ⟨F,graph,Ct⟩ := ck
  obtain ⟨A,tA,supp⟩ := nt
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K A B
  obtainₛ τ,law := ⟪p ∈ P | ∃ s q k,kpair0_sat_l(p,s,q) ∧ rd_entry0_sat_l(q,k,R) ∧
    rd_entry0_sat_l(k,s,F)⟫
  have named : Name_d N B τ := name_adjoin_l N (KP.exists_pair K) (KP.exists_union K) supp
    (fun p pp => by
      obtain ⟨s,sa,q,qb,code⟩ := (prod p).mp ((law p).mp pp).1
      exact ⟨s,q,code,sa,qb⟩)
  refine ⟨τ,named,fun s q => ?_⟩
  constructor
  · rintro ⟨p,pair,pp⟩
    obtain ⟨_,s',q',k,pair',qk,ks⟩ := (law p).mp pp
    obtain ⟨rfl,rfl⟩ := I.injective pair' pair
    exact ⟨k,qk,F,graph,ks⟩
  · rintro ⟨k,qk,ks⟩
    obtain ⟨p,pair,pr⟩ := qk
    obtain ⟨q',k',q'b,k'C,pair'⟩ := typed p pr
    obtain ⟨eqQ,eqK⟩ := I.injective pair' pair
    subst q'
    subst k'
    obtain ⟨s',ks'⟩ := (graph.2 C t Ct).1 k k'C
    have eq : s'=s := check_unique_l N W.1 (check_ind_l N W) b k s' s ⟨F,graph,ks'⟩ ks
    subst s'
    obtain ⟨u,uPair⟩ := I.total s q
    obtain ⟨v,vPair⟩ := I.total s b
    have vt := (graph.2 C t Ct).2 v |>.mpr ⟨k,s,k'C,ks',vPair⟩
    have sa := (supp_entry_l N supp tA (show Entry_d N s b t from ⟨v,vPair,vt⟩)).1
    exact ⟨u,uPair,(law u).mpr ⟨(prod u).mpr ⟨s,sa,q,q'b,uPair⟩,s,q,k,uPair,⟨p,pair,pr⟩,ks'⟩⟩

/-- Exact interpretation in the same actual HOD forcing extension:
the weighted name evaluates to the union of its accepted ground pairs. -/
theorem weighted_name_actual_value {B R z b D τ : (N).Domain} {H : M.Domain}
    (order : Cond_order_d N B R z) (generic : Generic_d N B R z (fun p => M.mem p.val H))
    (hb : M.mem b.val H)
    (rows : ∀ s q,Entry_d N s q τ ↔ ∃ k,Entry_d N q k D ∧ Check_d N b k s)
    {x} {a : M.Domain} (tx : Qval_d N B R z (fun p => M.mem p.val H) τ x)
    (va : HodVal Z S B H τ a) :
    ∀ k,M.mem k a ↔ ∃ q,M.mem q H ∧ Rd_entry_d q k D.val := by
  -- Keep the existing public parameter for compatibility.
  have _ := order
  have _ := tx
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,
      fun ⟨b,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨A,ta,supp,E,Y,F,edges,ev,tf⟩ := va
  intro k
  constructor
  · intro ka
    obtain ⟨s,sa,st,sk⟩ := ((ev.graph_l.2 _ _ tf).2.2 k).mp ka
    obtain ⟨_,_,q,qH,sq⟩ := (edges.read s τ.val).mp st
    obtain ⟨s₀,q₀,sq₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full sq
    obtain ⟨k₀,qk,chk⟩ := (rows s₀ q₀).mp sq₀
    have eq := hod_check_value Z S hb chk ⟨A,sa,supp,E,Y,F,edges,ev,sk⟩
    exact ⟨q₀.val,qH,eq.symm ▸
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 q₀ k₀ D).mp qk⟩
  · rintro ⟨q,qH,qk⟩
    obtain ⟨q₀,k₀,qk₀,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full qk
    have qb := (generic.proper q₀ qH).1
    have bb := (generic.proper b hb).1
    obtain ⟨s,cs,_,_⟩ := zf_check_l N W bb k₀
    have sq := (rows s q₀).mpr ⟨k₀,qk₀,cs⟩
    have sa := (supp_entry_l N supp ta sq).1
    obtain ⟨v,_,sv⟩ := ev.function.2.1 s.val sa
    have eq := hod_check_value Z S hb cs ⟨A,sa,supp,E,Y,F,edges,ev,sv⟩
    exact ((ev.graph_l.2 _ _ tf).2.2 k₀.val).mpr ⟨s.val,sa,
      (edges.read _ _).mpr ⟨sa,ta,q₀.val,qH,
        (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 s q₀ τ).mp sq⟩,eq ▸ sv⟩

#print axioms weighted_relation_name
#print axioms weighted_name_actual_value
end UltimateL.HODSeat.RelativeDegree.Vopenka
