import ColumnVpPrikryGroundCut
import YesMetaZFC.Model.Forcing.Homogeneous.HOD
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/- A genuine fixed-bound generic preservation theorem. The only
name beyond ground check names is g (e.g. the actual Prikry degree
sequence); it is required OD from the fixed ground parameter. No
selecting a least generic witness name: a single canonical formula
name reads the least bad subset in every generic. -/
theorem prikry_generic_hod_preservation {w F X U P L b g t C α E O : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (cc : Cc_d w X U)
    (order0 : Cond_order_d M P L P) (ct : MathiasTree Z w F X U t C)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ MathiasOrder p q)
    (bp : M.mem b P) (_ng : Name_d M P g)
    (ef : M.IsSetFunctionFromTo J E w α) (eo : M.IsSetSurjectiveOnto J E w α)
    (oa : M.IsOrdinal α) (of' : Ob_d O F) (ox : Ob_d O X) (ou : Ob_d O U)
    (op : Ob_d O P) (ol : Ob_d O L) (ob : Ob_d O b) (og : Ob_d O g)
    (os : Ob_d O t) (oc : Ob_d O C) :
    ∃ V p H,MathiasTree Z w F X U t V∧M.MemberSubset V C∧KPair_d M p t V∧
      PrikryGroundODCut (M:=M) O α H∧
      ∀ (G : M.Domain→Prop),(gen : Generic_d M P L P G)→G p→G b→
        ∀ (e : FullMap M (extension_l M Z P L P G)),
        (∀ a s,Check_d M b a s→Qval_d M P L P G s (e.map a))→
        ∀ g' : Name_quot_l M P L P G,Qval_d M P L P G g g'→
        ∀ q,KPair_d (extension_l M Z P L P G) q (e.map O) g'→
        ∀ y,(extension_l M Z P L P G).MemberSubset y (e.map α)→Ob_d q y→
          ∃ Y,M.MemberSubset Y α∧Hb_d O Y∧e.map Y=y := by
  obtain ⟨H,ho,hr⟩ := prikry_ground_cut_exists Z (O:=O) oa
  obtain ⟨a,ca,an,_⟩ := zf_check_l M Z bp O
  obtain ⟨v,cv,vn,_⟩ := zf_check_l M Z bp α
  obtain ⟨h,ch,hn,_⟩ := zf_check_l M Z bp H
  obtain ⟨τ,nt,law⟩ := prikry_formula_name_exists Z prikryOutsideFormula_closed (L:=L)
    (α:=α) (u:=a) (v:=g) (a:=v) (h:=h) bp
  have odτ := prikry_formula_name_od Z prikryOutsideFormula_closed op ol ob (ob_ordinal_l Z O oa)
    (check_is_ob Z ob (ob_parameter_l Z O) ca) og (check_is_ob Z ob (ob_ordinal_l Z O oa) cv)
    (check_is_ob Z ob ho ch) law
  obtain ⟨V,p,Y,vt,vc,pv,Ys,Yhod,dec⟩ := prikry_od_counted_name Z hw dc space ult cc order0 ct pc order
    bp nt ef eo oa of' ox ou op ol ob odτ os oc
  refine ⟨V,p,H,vt,vc,pv,hr,?_⟩
  intro G gen pg bg e checks g' gv q qp y ys yo
  let N := extension_l M Z P L P G
  let W := preserves_zf_l order0 Z gen
  have yh : N.mem y (e.map H) := by
    by_cases yes : N.mem y (e.map H)
    · exact yes
    · exfalso
      obtain ⟨z,pick⟩ := prikry_outside_pick W (O:=e.map O) (g:=g') (α:=e.map α) (H:=e.map H)
        ⟨y,ys,yes,q,qp,yo⟩
      obtain ⟨x,tx⟩ := name_value_l (R:=L) (z:=P) (U:=G) nt
      let f : Env N 4 := ⟨fun i=>[e.map O,g',e.map α,e.map H].get i,fun _=>g'⟩
      have vals : ∀ i : Fin 4,Qval_d M P L P G ([a,g,v,h].get i) (f.bound i) :=
        Fin.cases (checks O a ca) (Fin.cases gv (Fin.cases (checks α v cv) (Fin.cases (checks H h ch) (fun i=>i.elim0))))
      have read := prikry_formula_name_read Z prikryOutsideFormula_closed order0 gen
        (⟨fun i=>[a,g,v,h].get i,fun _=>P⟩ : Env M 4) f vals law tx
      have hit u : Formula.satisfies (⟨Surface.sp_cons u f.bound,f.free⟩ : Env N 5) prikryOutsideFormula↔
          PrikryOutsideBit W u (e.map O) g' (e.map α) (e.map H) :=
        prikryOutsideFormula_read W _
      have same : x=z := W.1.eq_of_same_members _ _ fun u=>by
        constructor
        · intro ux
          obtain ⟨i,s,ia,ck,sv,uh⟩ := (read u).mp ux
          obtain ⟨z',zp,uz'⟩ := (hit u).mp uh
          exact prikry_outside_unique W zp pick ▸ uz'
        · intro uz
          obtain ⟨i,ia,rfl⟩ := (e.full α u).mp (pick.1 u uz)
          obtain ⟨s,ck,_,_⟩ := zf_check_l M Z bp i
          exact (read (e.map i)).mpr ⟨i,s,ia,ck,checks i s ck,(hit (e.map i)).mpr ⟨z,pick,uz⟩⟩
      obtain ⟨s,ck,sv⟩ := dec G gen pg bg v cv (e.map α) x (checks α v cv) tx (fun u ux=>pick.1 u (same ▸ ux))
      have eq : e.map Y=x := qval_unique_l (checks Y s ck) sv
      exact pick.2.1 (same ▸ (eq ▸ e.mem.mpr ((hr Y).mpr ⟨Ys,oa_bracket_l.mp (ha_oa_l Yhod)⟩)))
  obtain ⟨Y',Y'H,rfl⟩ := (e.full H y).mp yh
  obtain ⟨sub,od⟩ := (hr Y').mp Y'H
  exact ⟨Y',sub,ha_of_members_l Z (oa_bracket_l.mpr od) (fun i iy=>ha_ordinal_l Z false O (oa.mem (sub i iy))),rfl⟩

#print axioms prikry_generic_hod_preservation
end UltimateL.RouteCol
