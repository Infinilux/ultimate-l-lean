import ColumnLCFDPartialCover
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCFormulaAtom / lcFormulaAtom_m (w R X model C N z o t u D H c r) in M using Z,I,Z.1 :=
  ⟪∃v∈R,∃y∈R,GhSplit(w,r,v,y)∧
    ∃n∈w,rd_entry0_sat_l(z,n,v)∧∃a∈C,rd_entry0_sat_l(a,n,N)∧
    ∃f,Fn0_d(w,X,f)∧rd_entry0_sat_l(z,y,f)∧rd_entry0_sat_l(o,H,f)∧
      rd_entry0_sat_l(t,c,f)∧rd_entry0_sat_l(u,D,f)∧satisfies_sat_l(w,model,a,f)⟫

theorem universal_atom_code {w R X model rel' C N z o t u D y:M.Domain}
    (real:Baire_d I w R) (src:Smdl_d I model X rel')
    (codes:Scode_d I w C) (number:M.IsSetInjectionFromTo I N C w)
    (nz:Num_d 0 z) (no:Num_d 1 o) (nt:Num_d 2 t) (nu:Num_d 3 u)
    (dx:M.mem D X) (yr:M.mem y R) (yx:M.mem y X)
    (φ:Formula 1 4) (cl:φ.FreeClosed):
    ∃r,M.mem r R∧∀H c (hx:M.mem H X) (cx:M.mem c X),
      LCFormulaAtom Z w R X model C N z o t u D H c r↔
      Formula.satisfies (⟨fun i=>[⟨y,yx⟩,⟨H,hx⟩,⟨c,cx⟩,⟨D,dx⟩].get i,
        fun _=>⟨D,dx⟩⟩ : Env (smdl_structure_l I (R:=rel') src.2.1) 4) φ:=by
  obtain ⟨a,n,F,k,vs,ha,hv,read⟩:=source_compile_l I Z real.1 φ cl
  have ac:M.mem a C:=(codes a).mpr ⟨n,F,k,ha⟩
  obtain ⟨b,bw,ab⟩:=number.1.2.2 a ac
  obtain ⟨v,vf,vr⟩:=ZF.exists_constantFunction Z I (source:=w) bw
  have vv:M.mem v R:=(real.2 v).mpr vf
  obtain ⟨r,rr,split⟩:=gh_split_pair Z real vv yr
  have zw:=num_mem_l Z.1 real.1 nz
  have vz:vs 0=z:=num_unique_l Z.1 (hv 0) nz
  have vo:vs 1=o:=num_unique_l Z.1 (hv 1) no
  have vt:vs 2=t:=num_unique_l Z.1 (hv 2) nt
  have vu:vs 3=u:=num_unique_l Z.1 (hv 3) nu
  refine ⟨r,rr,fun H c hx cx=>?_⟩
  let ρ:Env (smdl_structure_l I (R:=rel') src.2.1) 4:=
    ⟨fun i=>[⟨y,yx⟩,⟨H,hx⟩,⟨c,cx⟩,⟨D,dx⟩].get i,fun _=>⟨D,dx⟩⟩
  obtain ⟨E,space⟩:=ZF.exists_functionSpace Z I w X
  have sat f (hf:M.IsSetFunctionFromTo I f w X)
      (zy:Rd_entry_d z y f) (oh:Rd_entry_d o H f) (tc:Rd_entry_d t c f) (ud:Rd_entry_d u D f):
      Satisfies_d I w model a f↔Formula.satisfies ρ φ:=by
    apply (satisfies_decode_l I Z.1 src ha space).trans
    apply read X rel' src.2.1 E space f ((space f).mpr hf) ρ
    exact Fin.cases (vz.symm ▸ zy) (Fin.cases (vo.symm ▸ oh)
      (Fin.cases (vt.symm ▸ tc) (Fin.cases (vu.symm ▸ ud) (fun i=>i.elim0))))
  constructor
  · rintro ⟨v',v'r,y',y'r,spl,m,mw,zm,a',a'c,a'm,f,ff,zy,oh,tc,ud,truth⟩
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split spl
    have mb:=((vr z m).mp zm).2
    subst m
    obtain rfl:=number.2 a a' b ab a'm
    exact (sat f (fn0_function_l K ff) zy oh tc ud).mp truth
  · intro truth
    have inj:Function.Injective vs:=fun i j eq=>Fin.ext (num_injective_l K (hv i) (eq.symm ▸ hv j))
    obtain ⟨f,ff,fa⟩:=senv_params_l I Z space src.2.1 vs (fun i=>(ρ.bound i).val) inj
      (fun i=>num_mem_l Z.1 real.1 (hv i)) (fun i=>(ρ.bound i).property)
    have fF:=(space f).mp ff
    have zy:Rd_entry_d z y f:=vz ▸ fa 0
    have oh:Rd_entry_d o H f:=vo ▸ fa 1
    have tc:Rd_entry_d t c f:=vt ▸ fa 2
    have ud:Rd_entry_d u D f:=vu ▸ fa 3
    exact ⟨v,vv,y,yr,split,b,bw,(vr z b).mpr ⟨zw,rfl⟩,a,ac,ab,
      f,fn0_of_function_l K fF,zy,oh,tc,ud,(sat f fF zy oh tc ud).mpr truth⟩

#print axioms universal_atom_code
end UltimateL.RouteCol.LCFD
