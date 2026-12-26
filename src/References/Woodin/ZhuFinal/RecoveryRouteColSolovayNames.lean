import ColumnSolovayIntersection
import YesMetaZFC.Model.Forcing.Extension.Isomorphism
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GroundPositive / groundPositive_m (P R b t a p) in M using Z.1 :=
  ⟪∃ s, check_sat_l(b,a,s) ∧ mem_force_sat_l(P,R,P,p,s,t)⟫
set_predicate GroundNegative / groundNegative_m (P R b t a p) in M using Z.1 :=
  ⟪∃ s, check_sat_l(b,a,s) ∧
    (∀ q, below_sat_l(P,R,P,q,p) → ¬ mem_force_sat_l(P,R,P,q,s,t))⟫

def NameGroundTrace (P R b t : M.Domain) (G : M.Domain → Prop) (a : M.Domain) : Prop :=
  ∃ p,G p ∧ GroundPositive P R b t a p

include Z in
theorem forcing_decision_tables {P R b X t : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P R P) (gen : Generic_d M P R P G)
    (hb : M.mem b P) :
    ∃ Y N,
      (∀ a,M.mem a X → ∀ p,M.mem p P → ∃ q,M.mem q P ∧ Rd_entry_d q p R ∧
        (Rd_entry_d a q Y ∨ Rd_entry_d a q N)) ∧
      (∀ a p,M.mem a X → G p → Rd_entry_d a p Y → NameGroundTrace P R b t G a) ∧
      (∀ a p,M.mem a X → G p → Rd_entry_d a p N → ¬ NameGroundTrace P R b t G a) := by
  obtainₛ A,pa := ⟪X × P⟫ using I
  obtainₛ Y,yr₀ := ⟪u ∈ A | ∃ a ∈ X, ∃ p ∈ P, kpair0_sat_l(u,a,p) ∧ GroundPositive(P,R,b,t,a,p)⟫ using I
  obtainₛ N,nr₀ := ⟪u ∈ A | ∃ a ∈ X, ∃ p ∈ P, kpair0_sat_l(u,a,p) ∧ GroundNegative(P,R,b,t,a,p)⟫ using I
  have yr a p : Rd_entry_d a p Y ↔ M.mem a X ∧ M.mem p P ∧ GroundPositive P R b t a p := by
    constructor
    · rintro ⟨u,up,uy⟩
      obtain ⟨_,v,vx,q,qp,pair,good⟩ := (yr₀ u).mp uy
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M up pair
      exact ⟨vx,qp,good⟩
    · rintro ⟨ax,pp,good⟩
      obtain ⟨u,up⟩ := I.total a p
      exact ⟨u,up,(yr₀ u).mpr ⟨(pa u).mpr ⟨a,ax,p,pp,up⟩,a,ax,p,pp,up,good⟩⟩
  have nr a p : Rd_entry_d a p N ↔ M.mem a X ∧ M.mem p P ∧ GroundNegative P R b t a p := by
    constructor
    · rintro ⟨u,up,uy⟩
      obtain ⟨_,v,vx,q,qp,pair,good⟩ := (nr₀ u).mp uy
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M up pair
      exact ⟨vx,qp,good⟩
    · rintro ⟨ax,pp,good⟩
      obtain ⟨u,up⟩ := I.total a p
      exact ⟨u,up,(nr₀ u).mpr ⟨(pa u).mpr ⟨a,ax,p,pp,up⟩,a,ax,p,pp,up,good⟩⟩
  refine ⟨Y,N,?_,?_,?_⟩
  · intro a ax p pp
    obtain ⟨s,sc,_,_⟩ := zf_check_l M Z hb a
    by_cases yes : ∃ q,Below_d M P R P q p ∧ Mem_force_d M P R P q s t
    · obtain ⟨q,qp,mp⟩ := yes
      exact ⟨q,qp.1,qp.2.2,.inl ((yr a q).mpr ⟨ax,qp.1,s,sc,mp⟩)⟩
    · exact ⟨p,pp,ord.refl p pp,.inr ((nr a p).mpr ⟨ax,pp,s,sc,fun q h m=>yes ⟨q,h,m⟩⟩)⟩
  · intro a p ax gp ap
    exact ⟨p,gp,((yr a p).mp ap).2.2⟩
  · rintro a p ax gp ap ⟨r,rg,s,sc,yes⟩
    obtain ⟨_,_,v,vc,no⟩ := (nr a p).mp ap
    obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b a v s vc sc
    obtain ⟨q,gq,qp,qr⟩ := gen.directed p r gp rg
    refine no q ⟨(gen.proper q gq).1,(gen.proper q gq).2,qp⟩
      ⟨(gen.proper q gq).1,fun u uq=>yes.2 u (below_trans_l ord yes.1 uq
      ⟨(gen.proper q gq).1,(gen.proper q gq).2,qr⟩)⟩

theorem actual_product_name_trace_intersection {P R Q S C L X b c t v : M.Domain}
    {G H : M.Domain → Prop}
    (po : Cond_order_d M P R P) (qo : Cond_order_d M Q S Q)
    (prod : Prod_d Z P R Q S C L)
    (gg : Generic_d M P R P G) (hh : Generic_d M Q S Q H)
    (pairgen : Generic_d M C L C (fun s=>∃ p q,G p ∧ H q ∧ KPair_d M s p q))
    (hb : M.mem b P) (hc : M.mem c Q)
    (agree : ∀ a,M.mem a X → (NameGroundTrace P R b t G a ↔ NameGroundTrace Q S c v H a)) :
    ∃ Y,∀ a,M.mem a Y ↔ M.mem a X ∧ NameGroundTrace P R b t G a := by
  obtain ⟨Y,N,ld,ly,ln⟩ := forcing_decision_tables Z po gg (X:=X) (t:=t) hb
  obtain ⟨V,W,rd,ry,rn⟩ := forcing_decision_tables Z qo hh (X:=X) (t:=v) hc
  exact product_decision_intersection Z po qo prod gg hh pairgen ld rd ly ln
    (fun a p ax hp ap=>(agree a ax).mpr (ry a p ax hp ap))
    (fun a p ax hp ap yes=>rn a p ax hp ap ((agree a ax).mp yes))

include Z in
theorem name_ground_trace_quot {P R b t a s : M.Domain} {G : M.Domain → Prop}
    (ord : Cond_order_d M P R P) (gen : Generic_d M P R P G)
    (cs : Check_d M b a s)
    {x y : Name_quot_l M P R P G} (qs : Qval_d M P R P G s x)
    (qt : Qval_d M P R P G t y) :
    NameGroundTrace P R b t G a ↔ x ∈ y := by
  refine (?_ : NameGroundTrace P R b t G a ↔ ∃ p,G p ∧ Mem_force_d M P R P p s t).trans
    (qval_mem_forcing_l ord Z gen qs qt)
  constructor
  · rintro ⟨p,gp,v,vc,mp⟩
    obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b a s v cs vc
    exact ⟨p,gp,mp⟩
  · rintro ⟨p,gp,mp⟩
    exact ⟨p,gp,s,cs,mp⟩
#print axioms actual_product_name_trace_intersection
#print axioms name_ground_trace_quot
end UltimateL.RouteCol
