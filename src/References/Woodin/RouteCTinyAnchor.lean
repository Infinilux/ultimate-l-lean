import RouteBGraphAssembly
import RouteBFixedPresented
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.HODSeat.RouteB
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate TailEq / tailEq_m (w z k p a) in M using Z.1 :=
 ⟪rd_entry0_sat_l(z,k,a) ∧ ∀ i ∈ w, ∀ j ∈ w, KP.succ0_sat_l(j,i) →
   ∀ v ∈ w, rd_entry0_sat_l(i,v,p) → rd_entry0_sat_l(j,v,a)⟫
theorem tailEq_delta {n} (w z k p a : Term n) : (tailEq_m w z k p a).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (KP.succ0_delta_l ..)
   (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))

theorem tailEq_iff {w z k p a : M.Domain} (om : M.IsOmega w) (zero : ∀ i,¬M.mem i z)
    (_kw : M.mem k w) (pf : Fn0_d w w p) (af : Fn0_d w w a) :
    TailEq w z k p a ↔ Cons_d J z k p a := by
  constructor
  · intro e
    obtain ⟨h,q,_,qf,con⟩ := tail_omega_l J Z om zero (fn0_function_l K af)
    have zh := (con.2 z h).mpr (.inl ⟨rfl,rfl⟩)
    obtain rfl := (fn0_function_l K af).1.2 z h k zh e.1
    have eq : p=q := pf.ext_l Z.1 (fn0_of_function_l K qf) (by
      intro i iw
      obtain ⟨v,vw,iv⟩ := pf.2.1 i iw
      obtain ⟨j,ji,jw⟩ := om.1.2 i iw
      exact ⟨v,iv,(Cons_d.successor_l J Z om zero iw ji con).mp (e.2 i iw j jw ji v vw iv)⟩)
    exact eq.symm ▸ con
  · intro con
    exact ⟨(con.2 z k).mpr (.inl ⟨rfl,rfl⟩),fun i iw j _ ji v _ iv =>
      (Cons_d.successor_l J Z om zero iw ji con).mpr iv⟩

set_predicate TinyRoute / tinyRoute_m (w f g z b i a p) in M using Z.1 :=
 ⟪Fn0_d(w,w,a) ∧ Fn0_d(w,w,p) ∧ i ∈ w ∧ ∃ k ∈ w,∃ l ∈ w,∃ r ∈ w,
   rd_entry0_sat_l(z,k,a) ∧ rd_entry0_sat_l(k,l,f) ∧ rd_entry0_sat_l(k,r,g) ∧
   ((Formula.satisfies_extensionalEq_iff_eq(r,b) ∧ Formula.satisfies_extensionalEq_iff_eq(i,l) ∧ TailEq(w,z,k,p,a)) ∨ (¬ Formula.satisfies_extensionalEq_iff_eq(r,b) ∧ Formula.satisfies_extensionalEq_iff_eq(i,z) ∧ Formula.satisfies_extensionalEq_iff_eq(p,a)))⟫
theorem tinyRoute_delta {n} (w f g z b i a p : Term n) : (tinyRoute_m w f g z b i a p).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (.mem _ _) (.existsMem _ (.existsMem _
   (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.disj (.conj (.atom _ _ _) (.conj (.atom _ _ _) (tailEq_delta ..)))
     (.conj (.neg (.atom _ _ _)) (.conj (.atom _ _ _) (.atom _ _ _))))))))))))

theorem tinyRoute_iff {w f g z b i a p : M.Domain} (om : M.IsOmega w) (zero : ∀ i,¬M.mem i z)
    (idx : Kc_index_d J w f g) :
    TinyRoute w f g z b i a p ↔ AnchorRoute Z w f g z b i a p := by
  constructor
  · rintro ⟨af,pf,iw,k,kw,l,_,r,_,zk,kl,kr,h⟩
    refine ⟨af,pf,iw,k,l,r,zk,kl,kr,?_⟩
    rcases h with ⟨e,e',t⟩|t
    · exact .inl ⟨e,e',(tailEq_iff Z om zero kw pf af).mp t⟩
    · exact .inr t
  · rintro ⟨af,pf,iw,k,l,r,zk,kl,kr,h⟩
    have kw := (af.bound_l zk).2
    refine ⟨af,pf,iw,k,kw,l,(idx.fst.bound_l kl).2,r,(idx.snd.bound_l kr).2,zk,kl,kr,?_⟩
    rcases h with ⟨e,e',t⟩|t
    · exact .inl ⟨e,e',(tailEq_iff Z om zero kw pf af).mpr t⟩
    · exact .inr t
#print axioms tinyRoute_iff
end UltimateL.RouteA

