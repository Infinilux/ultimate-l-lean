import UltimateL_WoodinGHWoodinTupleCarrier
import UltimateL_WoodinGHWoodinProductFrame

/-! The actual order P∞ restricted to HOD(p) of Woodin 1.58. A word
accepts a condition when it extends a correct real tuple of the
condition's own arity and that tuple's canonical code is true. Order
is semantic implication on these cylinders, computed on the original
ambient reals, and the entire order is a *set* in HOD(p). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive BooleanZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

set_predicate GhWoodinTupleAt / ghWoodinTupleAt_m (w S p a t) in M using Z, K, Z.1, J :=
  ⟪∃ n∈w, ∃ q, kpair0_sat_l(a,n,q) ∧ ∃ A B O z L C, GhWoodinTupleStratum(w,n,A) ∧
    GhWideFibre(w,S,p,A,B,O,z,L,C) ∧ q∈B ∧ q≠z ∧ ∃ s x R, baire_sat_l(w,R) ∧
      fn0_sat_l(n,R,s) ∧ s ⊆ t ∧ x∈A ∧ rs_pack_sat_l(w,s,x) ∧ GhWideAt(w,S,L,q,x)⟫
set_predicate GhWoodinTupleImplies / ghWoodinTupleImplies_m (w S p a b) in M using Z, K, Z.1, J :=
  ⟪∀ t, GhWoodinTupleAt(w,S,p,a,t) → GhWoodinTupleAt(w,S,p,b,t)⟫
set_predicate GhWoodinTupleOrder / ghWoodinTupleOrder_m (w S p P O) in M using Z, K, Z.1, J :=
  ⟪Formula.satisfies_isRelation_iff(O) ∧ ∀ a b, rd_entry0_sat_l(a,b,O) ↔
     a∈P ∧ b∈P ∧ GhWoodinTupleImplies(w,S,p,a,b)⟫

theorem gh_woodin_tuple_monotone {w S p a t s : M.Domain} (sub : M.MemberSubset s t)
    (hit : GhWoodinTupleAt Z w S p a s) : GhWoodinTupleAt Z w S p a t := by
  obtain ⟨n,nw,q,pq,A,B,O,z,L,C,st,fb,qb,nz,r,x,R,br,rf,rs,xa,pack,yes⟩ := hit
  exact ⟨n,nw,q,pq,A,B,O,z,L,C,st,fb,qb,nz,r,x,R,br,rf,fun i ir => sub i (rs i ir),xa,pack,yes⟩

theorem gh_woodin_tuple_positive_witness {w R S p P : M.Domain} (real : Baire_d J w R)
    (words : Fseq_space_d J w w S) (carrier : GhWoodinTupleCarrier Z w S p P) {a : M.Domain} (ap : M.mem a P) :
    ∃ n s, M.mem n w ∧ Fn0_d n R s ∧ GhWoodinTupleAt Z w S p a s := by
  obtain ⟨n,nw,q,pq,A,B,O,z,L,C,st,fb,qb,nz⟩ := (carrier a).mp ap
  obtain ⟨A',B',O',z',L',C',st',fb',_,nonempty,_⟩ := gh_woodin_tuple_fibre Z real words p nw
  obtain rfl : A'=A := Z.1.eq_of_same_members _ _ fun x => (st' x).trans (st x).symm
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_wide_fibre_unique Z fb' fb
  let qi : (hb_model_l Z p).Domain := ⟨q,ha_trans_l B'.property qb⟩
  obtain ⟨s,x,ss,pack,xa,hit⟩ := nonempty qi qb (fun eq => nz (fun v => (congrArg (M.mem v) (congrArg Subtype.val eq)).to_iff))
  exact ⟨n,s,nw,ss,n,nw,q,pq,_,B'.val,O'.val,z'.val,L'.val,C'.val,st,fb',qb,nz,
    s,x,R,real,ss,fun _ h => h,xa,pack,hit⟩

theorem gh_woodin_tuple_order {w R S p : M.Domain} (real : Baire_d J w R)
    (words : Fseq_space_d J w w S) :
    let N := hb_model_l Z p
    ∃ P O : N.Domain, GhWoodinTupleCarrier Z w S p P.val ∧
      GhWoodinTupleOrder Z w S p P.val O.val ∧ Cond_order_d N P O P := by
  let N := hb_model_l Z p
  obtain ⟨P,hp,pc⟩ := gh_woodin_tuple_carrier Z real words p
  obtainₛ O,rel,rd := ⟪a,b ∈ P | GhWoodinTupleImplies(w,S,p,a,b)⟫ using J
  have law : GhWoodinTupleOrder Z w S p P O := ⟨rel.1,rd⟩
  let φ : UnarySchema 4 := ⟨closedₛ ghWoodinTupleOrder_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [w,S,p,P].get i,fun _ => p⟩
  have od : Ob_d p O := by
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p (real.1.isOrdinal K))
      (Fin.cases (oa_bracket_l.mp (ha_oa_l (gh_wide_fseq_hod Z real.1 words p)))
      (Fin.cases (ob_parameter_l Z p) (Fin.cases (oa_bracket_l.mp (ha_oa_l hp)) (fun i => i.elim0)))))
    intro s
    have read : φ.denote ρ s ↔ GhWoodinTupleOrder Z w S p P s := by
      simp only [φ,schema_eval,ghWoodinTupleOrder_sat_l Z]
      rfl
    exact read.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 law.1 (fun a b => (h.2 a b).trans (law.2 a b).symm),
      fun eq => eq.symm ▸ law⟩
  have ho : Hb_d p O := ha_of_members_l Z (oa_bracket_l.mpr od) (fun r ro => by
    obtain ⟨a,b,pr⟩ := rel.1 r ro
    obtain ⟨ap,bp,_⟩ := (rd a b).mp ⟨r,pr,ro⟩
    exact ha_kpair_l Z (ha_trans_l hp ap) (ha_trans_l hp bp) pr)
  let e := rowMap Z p
  let V := hb_model_zf_l Z p
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP V)) Z.1
  let P' : N.Domain := ⟨P,hp⟩
  let O' : N.Domain := ⟨O,ho⟩
  have eq (a b : N.Domain) : Entry_d N a b O' ↔ M.mem a.val P ∧ M.mem b.val P ∧
      GhWoodinTupleImplies Z w S p a.val b.val := (ent a b O').trans (rd a.val b.val)
  refine ⟨P',O',pc,law,fun a ap => (eq a a).mpr ⟨ap,ap,fun _ h => h⟩,?_,?_⟩
  · intro a b c ap _ cp ab bc
    exact (eq a c).mpr ⟨ap,cp,fun t h => ((eq b c).mp bc).2.2 t (((eq a b).mp ab).2.2 t h)⟩
  · intro a _ aP
    exact (KP.mem_irrefl_d K P ((eq a P').mp aP).2.1).elim

#print axioms gh_woodin_tuple_monotone
#print axioms gh_woodin_tuple_positive_witness
#print axioms gh_woodin_tuple_order
end UltimateL.Intro.RankMarker
