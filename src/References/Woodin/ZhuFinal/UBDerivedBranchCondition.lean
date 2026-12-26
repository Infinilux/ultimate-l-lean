import UBDerivedPairForcingTruth
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 3000000

noncomputable def vpBranchFormula:Formula 1 3:=branch_m (.bound 0) (.bound 1) (.bound 2)
theorem vpBranchFormula_closed:vpBranchFormula.FreeClosed:=branch_m_freeClosed _ _ _ rfl rfl rfl

include Z in
theorem vp_branch_condition {P L b W a τ r:M.Domain}(O:Cond_order_d M P L P)
    (bp:M.mem b P)(top:∀p,M.mem p P→Rd_entry_d p b L)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)(bg:G b)(rg:G r)
    (e:FullMap M (extension_l M Z P L P G))(ground:∀a,Gval_d M P L P G a (e.map a))
    {T:(extension_l M Z P L P G).Domain}(tv:Qval_d M P L P G τ T)
    (br:Branch_d (e.map W) T (e.map a)):
    ∃p,G p∧Below_d M P L P p r∧
      ∀H,(hg:Generic_d M P L P H)→H p→∀k:FullMap M (extension_l M Z P L P H),
        (∀v,Gval_d M P L P H v (k.map v))→∀T',Qval_d M P L P H τ T'→Branch_d (k.map W) T' (k.map a):=by
  obtain ⟨nw,wc,wn,_⟩:=zf_check_l M Z bp W
  obtain ⟨na,ac,an,_⟩:=zf_check_l M Z bp a
  let ρ:Env M 3:=⟨fun i=>[nw,τ,na].get i,fun _=>b⟩
  let η:Env (extension_l M Z P L P G) 3:=⟨fun i=>[e.map W,T,e.map a].get i,fun _=>T⟩
  have vals i:Qval_d M P L P G (ρ.bound i) (η.bound i):=Fin.cases (vp_checked_value Z O gen bg e ground wc)
    (Fin.cases tv (Fin.cases (vp_checked_value Z O gen bg e ground ac) (fun i=>i.elim0))) i
  have sat:Formula.satisfies η vpBranchFormula:=(branch_sat_l η (.bound 0) (.bound 1) (.bound 2)).mpr br
  obtain ⟨p,pg,pf⟩:=(forcing_closed_truth_l Z O gen vpBranchFormula vpBranchFormula_closed ρ η vals).mpr sat
  obtain ⟨q,qg,qp,qr⟩:=gen.directed p r pg rg
  have qq:=gen.proper q qg
  have names i:Name_d M P (ρ.bound i):=Fin.cases wn (Fin.cases (qval_name_l tv) (Fin.cases an (fun i=>i.elim0))) i
  have qf:=(forces_closed_regular_l O Z vpBranchFormula vpBranchFormula_closed ρ names).1 p q
    (gen.proper p pg).1 ⟨qq.1,qq.2,qp⟩ pf
  refine ⟨q,qg,⟨qq.1,qq.2,qr⟩,?_⟩
  intro H hg hq k kg T' tv'
  have bg':H b:=hg.upward q b hq bp (top q qq.1)
  let ξ:Env (extension_l M Z P L P H) 3:=⟨fun i=>[k.map W,T',k.map a].get i,fun _=>T'⟩
  have vals' i:Qval_d M P L P H (ρ.bound i) (ξ.bound i):=Fin.cases (vp_checked_value Z O hg bg' k kg wc)
    (Fin.cases tv' (Fin.cases (vp_checked_value Z O hg bg' k kg ac) (fun i=>i.elim0))) i
  exact (branch_sat_l ξ (.bound 0) (.bound 1) (.bound 2)).mp
    ((forcing_closed_truth_l Z O hg vpBranchFormula vpBranchFormula_closed ρ ξ vals').mp ⟨q,hq,qf⟩)

include Z in
theorem vp_local_branch_from_condition {w F X U P L b p0 τ t W T a p C:M.Domain}
    (count:∃d:Nat→M.Domain,Function.Surjective d)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (pp:M.mem p P)(p0p:Rd_entry_d p p0 L)(nt:Name_d M P τ)
    (pair:KPair_d M p t C)(ct:MathiasTree Z w F X U t C)
    (law:VpPureNodeTree Z w F X U P L b p0 τ t W T)
    (valid:∀H,(hg:Generic_d M P L P H)→H p→∀k:FullMap M (extension_l M Z P L P H),
        (∀v,Gval_d M P L P H v (k.map v))→∀T',Qval_d M P L P H τ T'→Branch_d (k.map W) T' (k.map a)):
    Branch_d W T a:=by
  intro v vw va
  obtain ⟨av,ck,_,_⟩:=zf_check_l M Z bp v
  have force:=vp_checked_mem_force Z count O bp top pp ck nt (by
    intro H hg hp k kg T' tv'
    exact valid H hg hp k kg T' tv' (k.map v) (k.mem.mpr vw) ((image_subset_iff_l k.map k.inj k.full).mpr va))
  exact (law v).mpr ⟨vw,C,ct,p,pp,av,pair,p0p,ck,force⟩

#print axioms vp_branch_condition
#print axioms vp_local_branch_from_condition
end UltimateL.HODSeat.RelativeDegree.Vopenka
