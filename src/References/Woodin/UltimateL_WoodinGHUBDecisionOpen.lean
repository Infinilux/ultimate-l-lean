import UltimateL_WoodinGHUBCompareTransport
import UltimateL_DenseDecisions

/-! Interpret the actual left-branch comparison by one ground open set
for every generic of the open-set forcing. No assumption that there
are enough generics in the metatheory occurs in this construction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

open UltimateL.Maximality
variable {w R X τ P U f Q F T n : M.Domain} (o : OpenPoset (M:=M) X τ P U)

set_predicate GhUBAccept / ghUBAccept_m (a:8) bound in M using Z,Z.1,I satisfies ghUBAccept_sat_l :=
  ⟪∃ b, Selected(a[1] ,a[2] ,a[3] ,a[0] ,b) ∧ GhUBCompare(a[1] ,a[4] ,a[5] ,a[6] ,a[7] ,b)⟫

attribute [local simp] ghUBAccept_m_freeClosed in
set_predicate GhUBForces / ghUBForces_m (X P U μ w R f Q F T n p) in M using
    ghUBAccept_m,ghUBAccept_m_freeClosed,Z.1,Z :=
  ⟪∃ a:8, Formula.satisfies_extensionalEq_iff_eq(a[0] ,μ) ∧
    check_sat_l(X,w,a[1]) ∧ check_sat_l(X,R,a[2]) ∧ check_sat_l(X,f,a[3]) ∧
    check_sat_l(X,Q,a[4]) ∧ check_sat_l(X,F,a[5]) ∧ check_sat_l(X,T,a[6]) ∧
    check_sat_l(X,n,a[7]) ∧ force_at_anchor_sat_l(a,P,U,P,p,X)⟫

include Z o in
private theorem gh_ub_open_union {B} {A : M.Domain → Prop}
    (read : ∀ p, M.mem p B ↔ M.mem p P ∧ A p) :
    ∃ L, M.mem L τ ∧ ∀ H, Generic_d M P U P H → (H L ↔ ∃ p, H p ∧ A p) := by
  obtain ⟨L,op,lu⟩ := o.open_union _ read
  refine ⟨L,op,fun H g => ⟨?_,?_⟩⟩
  · intro gl
    obtainₛ D,dr := ⟪q ∈ P | ∃ p ∈ B, q ⊆ p⟫
    have den : Dense_d M P U P (fun q => M.mem q D) L := by
      rintro q ⟨hq,_,ql⟩
      obtain ⟨x,xq⟩ := ((o.carrier q).mp hq).2
      obtain ⟨p,hp,xp,ap⟩ := (lu x).mp (((o.order _ _).mp ql).2.2 x xq)
      obtain ⟨r,hr,_,rq,rp⟩ := o.common hq hp xq xp
      exact ⟨r,⟨hr,fun h => KP.mem_irrefl_d K P (h ▸ hr),rq⟩,
        (dr r).mpr ⟨hr,p,(read p).mpr ⟨hp,ap⟩,((o.order _ _).mp rp).2.2⟩⟩
    obtain ⟨q,gq,qd⟩ := g.meets L gl D den
    obtain ⟨hq,p,pb,qp⟩ := (dr _).mp qd
    obtain ⟨hp,ap⟩ := (read _).mp pb
    exact ⟨p,g.upward _ _ gq hp ((o.order _ _).mpr ⟨hq,hp,qp⟩),ap⟩
  rintro ⟨p,gp,ap⟩
  have hp := (g.proper p gp).1
  have sub : M.MemberSubset p L := fun x xp => (lu x).mpr ⟨p,hp,xp,ap⟩
  obtain ⟨x,xp⟩ := ((o.carrier p).mp hp).2
  have lp := (o.carrier L).mpr ⟨op,x,sub x xp⟩
  exact g.upward p L gp lp ((o.order _ _).mpr ⟨hp,lp,sub⟩)


include Z o in
theorem gh_ub_decision_open
    (nonempty : ∃ x, M.mem x X)
    (cont : Continuous (M:=M) w R X τ f) (real : Baire_d I w R) (Q F T n : M.Domain) :
    ∃ L, M.mem L τ ∧ ∀ H (g : Generic_d M P U P H),
      let E := extension_l M Z P U P H
      let W := preserves_zf_l (o.cond Z) Z g
      ∃ (k : FullMap M E) (h b : E.Domain),
        (∀ p, Gval_d M P U P H p (k.map p)) ∧
        (∀ y, E.mem y h ↔ ∃ p, H p ∧ k.map p=y) ∧
        Selected (M:=E) (k.map w) (k.map R) (k.map f) h b ∧
        (H L ↔ GhUBCompare W (k.map w) (k.map Q) (k.map F) (k.map T) (k.map n) b) := by
  have hx := (o.carrier X).mpr ⟨o.top.1.1,nonempty⟩
  obtain ⟨μ,hn,gn⟩ := generic_name_l Z hx
  obtainₛ B,read := ⟪p ∈ P | GhUBForces(X,P,U,μ,w,R,f,Q,F,T,n,p)⟫
  obtain ⟨L,op,hit⟩ := gh_ub_open_union Z o read
  refine ⟨L,op,?_⟩
  intro H g E W
  have gx := o.maximum g
  obtain ⟨k',checks,full,inj⟩ := check_map_l (o.cond Z) Z g gx
  let k : FullMap M E := ⟨k',inj,full⟩
  have ground x := (gval_check_map_l (o.cond Z) Z g gx k' checks x (k' x)).mpr rfl
  obtain ⟨h,hh⟩ := name_value_l (R:=U) (z:=P) (U:=H) hn
  have gh y : E.mem y h ↔ ∃ p, H p ∧ k.map p=y := by
    constructor
    · intro hy
      obtain ⟨s,a,sa,ga,sy⟩ := (qval_mem_l (o.cond Z) Z g hh).mp hy
      exact ⟨a,ga,qval_unique_l (checks a s ((gn s a).mp sa).2) sy⟩
    rintro ⟨a,ga,rfl⟩
    obtain ⟨s,check,_,_⟩ := zf_check_l M Z hx a
    exact (qval_mem_l (o.cond Z) Z g hh).mpr
      ⟨s,a,(gn s a).mpr ⟨(g.proper a ga).1,check⟩,ga,checks a s check⟩
  obtain ⟨b,sel⟩ := selected_generic Z W k o cont real g h gh
  refine ⟨k,h,b,ground,gh,sel,?_⟩
  let η : Env E 8 :=
    ⟨fun i => [h,k.map w,k.map R,k.map f,k.map Q,k.map F,k.map T,k.map n].get i,fun _ => k.map X⟩
  have readout : Formula.satisfies η ghUBAccept_m ↔
      GhUBCompare W (k.map w) (k.map Q) (k.map F) (k.map T) (k.map n) b := by
    refine (ghUBAccept_sat_l W η).trans ⟨?_,fun yes => ⟨b,sel,yes⟩⟩
    rintro ⟨c,sc,yes⟩
    have eq : b=c := by
      apply Fn0_d.ext_l W.1 sel.1 sc.1
      intro i hi
      obtain ⟨j,hj,ij⟩ := sel.1.2.1 i hi
      exact ⟨j,ij,(sc.2 i hi j hj).mpr ((sel.2 i hi j hj).mp ij)⟩
    exact eq.symm ▸ yes
  have holds (a : Fin 8 → M.Domain) (eq : a 0=μ)
      (cw : Check_d M X w (a 1)) (cR : Check_d M X R (a 2)) (cf : Check_d M X f (a 3))
      (cQ : Check_d M X Q (a 4)) (cF : Check_d M X F (a 5)) (cT : Check_d M X T (a 6))
      (cn : Check_d M X n (a 7)) : ∀ i, Qval_d M P U P H (a i) (η.bound i) :=
    Fin.cases (show Qval_d M P U P H (a 0) h from eq.symm ▸ hh)
      (Fin.cases (checks w _ cw) (Fin.cases (checks R _ cR) (Fin.cases (checks f _ cf)
        (Fin.cases (checks Q _ cQ) (Fin.cases (checks F _ cF) (Fin.cases (checks T _ cT)
          (Fin.cases (checks n _ cn) (fun i => Fin.elim0 i))))))))
  refine (hit H g).trans (Iff.trans ?_ readout)
  constructor
  · rintro ⟨p,hp,a,eq,cw,cR,cf,cQ,cF,cT,cn,force⟩
    exact (forcing_closed_truth_l Z (o.cond Z) g ghUBAccept_m ghUBAccept_m_freeClosed
      ⟨a,fun _ => X⟩ η (holds a eq cw cR cf cQ cF cT cn)).mp ⟨p,hp,force⟩
  intro truth
  obtain ⟨tw,cw,_⟩ := zf_check_l M Z hx w
  obtain ⟨tR,cR,_⟩ := zf_check_l M Z hx R
  obtain ⟨tf,cf,_⟩ := zf_check_l M Z hx f
  obtain ⟨tQ,cQ,_⟩ := zf_check_l M Z hx Q
  obtain ⟨tF,cF,_⟩ := zf_check_l M Z hx F
  obtain ⟨tT,cT,_⟩ := zf_check_l M Z hx T
  obtain ⟨tn,cn,_⟩ := zf_check_l M Z hx n
  let a : Fin 8 → M.Domain := fun i => [μ,tw,tR,tf,tQ,tF,tT,tn].get i
  obtain ⟨p,hp,force⟩ := (forcing_closed_truth_l Z (o.cond Z) g ghUBAccept_m ghUBAccept_m_freeClosed
      ⟨a,fun _ => X⟩ η (holds a rfl cw cR cf cQ cF cT cn)).mpr truth
  exact ⟨p,hp,a,rfl,cw,cR,cf,cQ,cF,cT,cn,force⟩

#print axioms gh_ub_decision_open
end UltimateL.Intro.RankMarker
