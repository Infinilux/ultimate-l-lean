import UltimateL_WoodinIssue30TwoStepFormula

/-!
# Issue 30: a ground name for an actual tower representative

For a representative f on D use checked ordered pairs from L=ω×ω.
A weight p ≤ D certifies t when every point of p, projected to the
support of D, is sent by f to a real containing t. No external
well-foundedness or choice of a tower generic is used to make the name.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Accept / issue30Accept_m (X f p t) in M using I :=
  ⟪∀ z ∈ p, ∃ x, Stationary.ft_eval_sat_l(X,f,z,x) ∧ t ∈ x⟫

set_predicate Issue30Weight / issue30Weight_m (D L X f s p) in M using C, Z.1 :=
  ⟪Ft_le_d(p,D) ∧ ∃ t ∈ L, check_sat_l(D,t,s) ∧ Issue30Accept(X,f,p,t)⟫

set_predicate Issue30Name / issue30Name_m (Q D L X f ν) in M using C, Z.1 :=
  ⟪name_sat_l(Q,ν) ∧ ∀ s p, entry_sat_l(s,p,ν) ↔ p ∈ Q ∧ Issue30Weight(D,L,X,f,s,p)⟫

theorem issue30_tower_name {Q D : M.Domain} (dq : M.mem D Q) (L X f : M.Domain) :
    ∃ ν, Issue30Name C Q D L X f ν := by
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  let ψ : BinarySchema 1 := ⟨closedₛ check_m (.bound 2) (.bound 1) .newest⟩
  have sat t s : ψ.denote ρ t s ↔ Check_d M D t s := by
    simp only [ψ,schema_eval,check_sat_l M Z.1]; rfl
  have ex t (_ : M.mem t L) : ∃ s, ψ.denote ρ t s := by
    obtain ⟨s,cs,_,_⟩ := zf_check_l M Z dq t
    exact ⟨s,(sat t s).mpr cs⟩
  obtain ⟨B,collect⟩ := ZF.collection_exists_d Z ψ ρ L ex
  obtainₛ W, pool := ⟪s ∈ B | ∃ t ∈ L, check_sat_l(D,t,s)⟫
  have names s (hs : M.mem s W) : Name_d M Q s := by
    obtain ⟨_,t,_,ct⟩ := (pool s).mp hs
    exact check_name_l M (check_range_l M Z) dq ct
  let η : Env M 4 := ⟨fun i => [D,L,X,f].get i,fun _ => D⟩
  let χ : BinarySchema 4 := ⟨closedₛ issue30Weight_m
     (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest⟩
  have read s p : χ.denote η s p ↔ Issue30Weight C D L X f s p := by
    simp only [χ,schema_eval,issue30Weight_sat_l C]; rfl
  obtain ⟨ν,nν,_,rows⟩ := name_comp_l M Z χ η Q W names
  refine ⟨ν,nν,fun s p => (rows s p).trans ?_⟩
  constructor
  · rintro ⟨_,pq,wgt⟩
    exact ⟨pq,(read s p).mp wgt⟩
  · rintro ⟨pq,wgt⟩
    refine ⟨(pool s).mpr ?_,pq,(read s p).mpr wgt⟩
    obtain ⟨t,ht,ck,_⟩ := wgt.2
    obtain ⟨u,hu,cu⟩ := collect t ht
    obtain ⟨v,_,_,unique⟩ := zf_check_l M Z dq t
    have eq := (unique u ((sat t u).mp cu)).trans (unique s ck).symm
    exact ⟨eq ▸ hu,t,ht,ck⟩

section
variable {Q T : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b T ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d a b)
  (g : Generic_d M Q T Q G)
local_alias "N" => ft_structure_l Z order g

theorem issue30_accepted_edge (r : Ft_rep_m I G)
    {t : M.Domain} {c : (N).Domain} (im : Ft_image_d Z order g t c) :
    (N).mem c (ft_class_l Z order g r) ↔
      ∃ p, G p ∧ Ft_le_d (M:=M) p r.condition ∧ Issue30Accept C r.support r.graph p t := by
  obtain ⟨s,ct,rfl⟩ := im
  apply (ft_class_member_l Z order g s r).trans
  constructor
  · rintro ⟨p,gp,ps,pr,atp⟩
    refine ⟨p,gp,pr,fun z hz => ?_⟩
    obtain ⟨u,x,us,xr,ux⟩ := atp z hz
    have eq := s.eval_unique_l I Z.1 us (ct.eval_l Z ps hz)
    exact ⟨x,xr,eq ▸ ux⟩
  · rintro ⟨p,gp,pr,hp⟩
    obtain ⟨q,gq,qs,qp⟩ := ft_generic_common_l order g s.generic gp
    refine ⟨q,gq,qs,ft_le_trans_l Z.1 qp pr,fun z hz => ?_⟩
    obtain ⟨X,Y,_,uy,_,trace⟩ := qp
    obtain ⟨u,hu,cap⟩ := trace z hz
    obtain ⟨x,xr,tx⟩ := hp u hu
    have below := (ft_le_read_l Z.1 uy r.union pr).1
    exact ⟨t,x,ct.eval_l Z qs hz,(r.eval_trace_l I below cap).mpr xr,tx⟩


local_alias "E" => extension_l M Z Q T Q G

theorem issue30_value_eq (O : Cond_order_d M Q T Q)
    (k : M.Domain → (E).Domain) (kg : ∀ a, Gval_d M Q T Q G a (k a))
    (kf : ∀ a y, (E).mem y (k a) ↔ ∃ x, M.mem x a ∧ k x = y)
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ x, (N).mem x a ∧ π x = y)
    (r : Ft_rep_m I G) {L ν : M.Domain}
    (name : Issue30Name C Q r.condition L r.support r.graph ν)
    (fixed : ∀ t, M.mem t L → ∃ c, Ft_image_d Z order g t c ∧ π c = k t)
    (sub : (E).MemberSubset (π (ft_class_l Z order g r)) (k L))
    {y : (E).Domain} (v : Qval_d M Q T Q G ν y) :
    y = π (ft_class_l Z order g r) := by
  have ZE := preserves_zf_l O Z g
  have ck {s t} (h : Check_d M r.condition t s) : Qval_d M Q T Q G s (k t) := by
    obtain ⟨j,jc,_,_⟩ := check_map_l O Z g r.generic
    have eq := (gval_check_map_l O Z g r.generic j jc t _).mp (kg t)
    exact eq ▸ jc t s h
  apply ZE.1.eq_of_same_members
  intro d
  apply (qval_mem_l (y:=d) O Z g v).trans
  constructor
  · rintro ⟨s,p,edge,gp,vd⟩
    obtain ⟨_,le,t,ht,ct,acc⟩ := (name.2 s p).mp edge
    obtain ⟨c,im,eq⟩ := fixed t ht
    have mem := (issue30_accepted_edge C order g r im).mpr ⟨p,gp,le,acc⟩
    exact (pf _ d).mpr ⟨c,mem,eq.trans (qval_unique_l (ck ct) vd)⟩
  · intro mem
    obtain ⟨t,ht,rfl⟩ := (kf L d).mp (sub d mem)
    obtain ⟨c,im,eq⟩ := fixed t ht
    rw [← eq] at mem
    obtain ⟨p,gp,le,acc⟩ :=
      (issue30_accepted_edge C order g r im).mp ((image_member_l π pi pf).mp mem)
    obtain ⟨s,ct,_,_⟩ := zf_check_l M Z (g.proper r.condition r.generic).1 t
    exact ⟨s,p,(name.2 s p).mpr ⟨(g.proper p gp).1,le,t,ht,ct,acc⟩,gp,ck ct⟩

end
#print axioms issue30_value_eq
#print axioms issue30_accepted_edge
#print axioms issue30_tower_name
end UltimateL.Intro.WeakCollapse
