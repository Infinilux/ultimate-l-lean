import UltimateL_WoodinSteelCaseTwoGenerator
import YesMetaZFC.Model.SetTheory.EM.BlueprintPacked
import YesMetaZFC.Model.SetTheory.Internal.FormulaFiniteRank
import YesMetaZFC.SetTheory.CumulativeOmega
/-! A real code for the finite-type diagram with a genuine distinguished
set C. The index labels finite formula/arity headers. The varying real is
in the first slot of a finite row, not a surrogate for C. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate SharpRow / sharpRow_m (w R o l F D b) in M using I,Z.1 :=
  ⟪∃ m ∈ w, ∃ t u h i c q n j, fn0_sat_l(m,R,t) ∧ Rs_code_d(w,t,b) ∧
    rd_entry0_sat_l(o,u,t) ∧ rd_entry0_sat_l(l,h,t) ∧ rd_entry0_sat_l(o,i,h) ∧
    rd_entry0_sat_l(c,i,F) ∧ n ∈ w ∧ fn0_sat_l(n,R,q) ∧ Rs_code_d(w,q,u) ∧
    kpair0_sat_l(j,c,q) ∧ j ∈ D⟫

theorem sharp_diagram_exists (w R o l F D : M.Domain) :
    ∃ A, ∀ y, M.mem y A ↔ M.mem y R ∧ SharpRow Z w R o l F D y := by
  obtainₛ A,ha := ⟪y ∈ R | SharpRow(w,R,o,l,F,D,y)⟫
  exact ⟨A,ha⟩

private theorem pack_cont {w R o t f : M.Domain} (real : Baire_d I w R)
    (pack : Rs_cons_map_d I w R o t f) : Map (M:=M) w R f := by
  refine ⟨fn0_of_function_l K pack.function,?_⟩
  intro x xr y _ xy i iw
  obtain ⟨n,s,nw⟩ := real.1.1.2 i iw
  refine ⟨n,nw,?_⟩
  intro z zr v _ zv near d id
  apply (pack.same_length x z y v xy zv n nw _ i s.predecessor_mem d).mp id
  intro k kn a
  refine ⟨near k kn a,?_⟩
  intro za
  obtain ⟨b,_,xb⟩ := ((real.2 _).mp xr).2.2 k ((real.1.isOrdinal K).transitive _ nw _ kn)
  have eq := ((real.2 _).mp zr).1.2 _ _ _ (near k kn b xb) za
  exact eq ▸ xb

theorem encoded_row {w R o l F V D A c h k : M.Domain}
    (real : Baire_d I w R) (zero : Num_d 0 o) (one : Num_d 1 l)
    (HF : M.IsSetInjectionFromTo I F V w) (idx : Rd_entry_d c k F)
    (hr : M.mem h R) (hk : Rd_entry_d o k h)
    (read : ∀ y, M.mem y A ↔ M.mem y R ∧ SharpRow Z w R o l F D y)
    {xs : List {x // M.mem x R}} {Q : M.Domain}
    (terms : ∀ x (hx : M.mem x R), ∃ q j,
      Wt_seq_d I (fun i => ((⟨x,hx⟩ :: xs).get i).val) q ∧
      KPair_d M j c q ∧ (M.mem j D ↔ M.mem x Q)) :
    Reduces (M:=M) w R Q A := by
  obtain ⟨o₁,t,f,mf,gf⟩ := bp_pack_map_l Z real xs
  let tag : List {x // M.mem x R} := [⟨h,hr⟩]
  obtain ⟨o₂,t₂,g,mg,gg⟩ := bp_pack_map_l Z real tag
  obtain ⟨P,pf,cmp⟩ := ZF.exists_compositionFunction Z I mf.function mg.function
  refine ⟨P,?_,?_⟩
  · refine ⟨fn0_of_function_l K pf,?_⟩
    intro x xr y yr xy i iw
    obtain ⟨_,u,xu,uy⟩ := (cmp _ _).mp xy
    have ur := mf.function.output_mem_of_pairMember xu
    obtain ⟨d,dw,ctrl⟩ := (pack_cont Z real mg).2 u ur y yr uy i iw
    refine ⟨d,dw,?_⟩
    intro x' xr' y' yr' xy' near
    obtain ⟨_,v,xv,vy⟩ := (cmp _ _).mp xy'
    apply ctrl v (mf.function.output_mem_of_pairMember xv) y' yr' vy
    intro a ad b ab
    apply (mf.same_length x x' u v xu xv d dw _ a ad b).mp ab
    intro k kd l'
    refine ⟨near k kd l',?_⟩
    intro h'
    obtain ⟨b',_,h0⟩ := ((real.2 _).mp xr).2.2 k ((real.1.isOrdinal K).transitive _ dw _ kd)
    exact (((real.2 _).mp xr').1.2 _ _ _ (near _ kd _ h0) h') ▸ h0
  intro x xr y yr xy
  obtain ⟨q,j,rows,jc,law⟩ := terms x xr
  obtain ⟨n,nn⟩ := num_exists_l K (xs.length+1)
  have nw := num_mem_l Z.1 real.1 nn
  have qf := rows.function_l I K nn (fun i => ((⟨x,xr⟩ :: xs).get i).property)
  obtain ⟨u,ur,up,uc⟩ := rs_pack_exists_l Z real nw qf
  have xu := gf x xr q u rows up
  let a : {x // M.mem x R} := ⟨u,ur⟩
  obtain ⟨U,us⟩ := wt_seq_exists_l I K (fun i => ((a :: tag).get i).val)
  obtain ⟨m,mm⟩ := num_exists_l K 2
  have mw := num_mem_l Z.1 real.1 mm
  have uf := us.function_l I K mm (fun i => ((a :: tag).get i).property)
  obtain ⟨v,_,vp,vc⟩ := rs_pack_exists_l Z real mw uf
  have uy := gg u ur U v us vp
  have eq := pf.1.2 x y v xy ((cmp x v).mpr ⟨xr,u,xu,uy⟩)
  subst v
  have Uo : Rd_entry_d (M:=M) o u U := (us.entries _ _).mpr ⟨0,zero,rfl⟩
  have Ul : Rd_entry_d (M:=M) l h U := (us.entries _ _).mpr ⟨1,one,rfl⟩
  constructor
  · intro xq
    exact (read _).mpr ⟨yr,m,mw,U,u,h,k,c,q,n,j,fn0_of_function_l K uf,vc,Uo,Ul,hk,idx,nw,
      fn0_of_function_l K qf,uc,jc,law.mpr xq⟩
  · intro ya
    obtain ⟨m',_,U',u',h',k',c',q',n',j',ff,vc',Uo',Ul',hk',idx',_,qf',uc',jc',jd⟩ :=
      ((read _).mp ya).2
    obtain rfl : U = U' := rs_code_unique_l Z real uf (fn0_function_l K ff) vc vc'
    obtain rfl : u=u' := uf.1.2 _ _ _ Uo Uo'
    obtain rfl : h=h' := uf.1.2 _ _ _ Ul Ul'
    obtain rfl : k=k' := ((real.2 _).mp hr).1.2 _ _ _ hk hk'
    obtain rfl : c=c' := HF.2 _ _ _ idx idx'
    obtain rfl : q=q' := rs_code_unique_l Z real qf (fn0_function_l K qf') uc uc'
    exact law.mp ((kpair_unique_l M Z.1 jc jc').symm ▸ jd)

#print axioms sharp_diagram_exists
end UltimateL.Intro.RankMarker.SteelCaseTwo
