import UBScaleNamePool
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {Q T w a b τ : M.Domain} (O : Cond_order_d M Q T Q)
variable {G : M.Domain → Prop} (g : Generic_d M Q T Q G) (gb : G b)
local_alias "E" => extension_l M Z Q T Q G
local_alias "ZE" => preserves_zf_l O Z g
variable (k : CheckedMap M E)
    (kc : ∀ a t, Check_d M b a t → Qval_d M Q T Q G t (k.map a))
variable {x : E.Domain} (value : Qval_d M Q T Q G τ x)
    (real : Fn0_d (k.map w) (k.map w) x)

include Z O g gb k kc value real in
set_option maxHeartbeats 1000000 in
/-- Converse root data in the actual small generic: choose one
accepted condition below the fixed check-base, forcing both the
same name's function type and the required signed query. Every
digit has a genuine accepted condition. -/
theorem generic_signed_name_root (φ : Formula 1 3) (hc : φ.FreeClosed) (sign : Bool)
    (answer : if sign then Formula.satisfies (⟨fun i=>[k.map w,k.map a,x].get i,fun _=>k.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies (⟨fun i=>[k.map w,k.map a,x].get i,fun _=>k.map w⟩ : Env E 3) φ) :
    ∃ p t, G p ∧ Rd_entry_d p b T ∧ Check_d M b w t ∧ Fn_name_d M Q T Q p t t τ ∧
      Formula.satisfies (⟨fun i=>[Q,T,w,a,b,τ,p].get i,fun _=>b⟩ : Env M 7) (signedQueryForce_m φ sign) ∧
      ∀ i j, Rd_entry_d (k.map i) (k.map j) x → ∃ q, G q ∧ Nentry_d Q T Q b τ i j q := by
  have bQ := (g.proper b gb).1
  obtain ⟨t,ct,_,_⟩ := zf_check_l M Z bQ w
  obtain ⟨s,cs,_,_⟩ := zf_check_l M Z bQ a
  let ρ : Env M 3 := ⟨fun i=>[t,s,τ].get i,fun _=>t⟩
  let η : Env E 3 := ⟨fun i=>[k.map w,k.map a,x].get i,fun _=>k.map w⟩
  have vals : Env_val_d Z ρ η := by
    intro u
    cases u with
    | bound i => exact Fin.cases (kc w t ct) (Fin.cases (kc a s cs) (Fin.cases value (fun j=>j.elim0))) i
    | free _ => exact kc w t ct
  have sat : Formula.satisfies η (signedQuery_m φ sign) := by
    refine (Formula.satisfies_conj_iff ..).mpr ⟨(fn0_sat_l ZE.1 η _ _ _).mpr real,?_⟩
    cases sign
    · exact (Formula.satisfies_neg_iff ..).mpr answer
    · exact answer
  obtain ⟨p1,gp1,fp1⟩ := (forcing_truth_l O Z g _ (signedQuery_closed φ hc sign) ρ η vals).mpr sat
  have ground v := (gval_check_map_l O Z g gb k.map kc v (k.map v)).mpr rfl
  obtain ⟨p2,t',w',gp2,ct',cw',typed⟩ := fn_name_of_value_l Z O g (D:=w) (A:=w) gb k.map ground value real
  have et := check_unique_l M Z.1 (check_ind_l M Z) b w t' t ct' ct
  have ew := check_unique_l M Z.1 (check_ind_l M Z) b w w' t cw' ct
  subst t'
  subst w'
  obtain ⟨q,gq,qp1,qp2⟩ := g.directed p1 p2 gp1 gp2
  obtain ⟨p,gp,pq,pb⟩ := g.directed q b gq gb
  have pQ := (g.proper p gp).1
  have pz := (g.proper p gp).2
  have qQ := (g.proper q gq).1
  have p1Q := (g.proper p1 gp1).1
  have p2Q := (g.proper p2 gp2).1
  have below1 : Below_d M Q T Q p p1 := ⟨pQ,pz,O.trans p q p1 pQ qQ p1Q pq qp1⟩
  have below2 : Below_d M Q T Q p p2 := ⟨pQ,pz,O.trans p q p2 pQ qQ p2Q pq qp2⟩
  have names : ∀ i, Name_d M Q (ρ.bound i) :=
    Fin.cases (qval_name_l (kc w t ct)) (Fin.cases (qval_name_l (kc a s cs)) (Fin.cases (qval_name_l value) (fun j=>j.elim0)))
  have f1 := (forces_closed_regular_l O Z _ (signedQuery_closed φ hc sign) ρ names).1 p1 p p1Q below1 fp1
  have force : Formula.satisfies (⟨fun i=>[Q,T,w,a,b,τ,p].get i,fun _=>b⟩ : Env M 7) (signedQueryForce_m φ sign) :=
    (signedQueryForce_read Z.1 φ hc sign _).mpr ⟨t,s,ct,cs,f1⟩
  have tn : ∀ i, Name_d M Q ((fn_env_l t t τ).bound i) :=
    fun i => fn_env_names_l typed.1 typed.2.1 typed.2.2.1 (.bound i)
  have typep : Fn_name_d M Q T Q p t t τ :=
    ⟨typed.1,typed.2.1,typed.2.2.1,
      (forces_closed_regular_l O Z _ fn_body_closed_l (fn_env_l t t τ) tn).1 p2 p p2Q below2 typed.2.2.2⟩
  exact ⟨p,t,gp,pb,ct,typep,force,fun i j ij => (nentry_truth_l Z O g gb value k.map kc i j).mpr ij⟩

#print axioms generic_signed_name_root
end UltimateL.HODSeat.UBScaleSource
