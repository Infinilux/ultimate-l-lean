import UltimateL_WoodinGHTreeFiber
import UltimateL_WoodinGHContinuous
import UltimateL_WoodinGHFiniteModulus
import UltimateL_WoodinGHVoteChartedBoundary
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/- A finite paired word is present if it can be extended to a full input
whose true continuous image and ordinal witness form an original branch. -/
set_predicate FPosNode / fPosNode_m (w p Q T f s) in M :=
  ⟪∃ a t y b, Fn0_d(w,w,a) ∧ Fn0_d(w,p,t) ∧ rd_entry0_sat_l(a,y,f) ∧
    GhPlayBranch(w,p,Q,T,y,t) ∧ Fn0_d(w,Q,b) ∧ Td_zip_d(a,t,b) ∧ s ⊆ b⟫

set_option maxHeartbeats 2500000 in
theorem ordinary_pullback_same_alphabet {w R p B C : M.Domain}
    (real : Baire_d J w R) (red : Reduces (M:=M) w R B C)
    (tree : GhOrdinaryProjection Z w p C) : GhOrdinaryProjection Z w p B := by
  obtain ⟨f,ct,eval⟩ := red
  obtain ⟨Q,H,T,pair,sp,_,proj⟩ := tree
  obtainₛ U,read := ⟪s ∈ H | FPosNode(w,p,Q,T,f,s)⟫
  have ut : Tree_d H U := by
    refine ⟨fun s u=>((read s).mp u).1,?_⟩
    intro s su d dh ds
    obtain ⟨_,a,t,y,b,af,tf,ay,path,bf,z,sb⟩ := (read s).mp su
    exact (read d).mpr ⟨dh,a,t,y,b,af,tf,ay,path,bf,z,fun v hv=>sb v (ds v hv)⟩
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  have cont := (gh_continuous_iff_prefix_map Z real idx).mpr ct
  refine ⟨Q,H,U,pair,sp,ut,?_⟩
  intro x xf
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  obtain ⟨y,yr,xy⟩ := cont.1.2.2 x xr
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  rw [eval x xr y yr xy,←proj y yf]
  constructor
  · intro hit
    obtain ⟨t,b,tf,bf,zip,branch⟩ := (tp_zip_branch_l Z pair xf).mp hit
    apply gh_play_projects_real Z real.1 pair sp (y:=t)
    refine ⟨yf,tf,?_⟩
    intro n nw s v sf sy vf vt
    obtain ⟨a,ai,ax,mod⟩ := cont.2 x y s xy ((idx s).mpr ⟨n,nw,fn0_function_l K sf⟩) sy
    obtain ⟨m,mw,af⟩ := (idx a).mp ai
    obtain ⟨k,kw,mk,nk⟩ := gh_max_nat Z (real.1.isOrdinal K) mw nw
    obtain ⟨h,hf,hcut,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K xf) kw
    obtain ⟨u,uf,ucut,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K tf) kw
    obtain ⟨r,rf,rcut,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K bf) kw
    have hu := fn0_of_function_l K hf
    have uu := fn0_of_function_l K uf
    have rr := fn0_of_function_l K rf
    have zu := zip.restrict_l Z hcut ucut rcut
    have rU := branch r ((sp r).mpr ⟨k,kw,rf⟩) ((ds_restrict_iff_l J rf (fn0_function_l K bf).1).mp rcut)
    obtain ⟨_,xx,tt,yy,bb,xF,tF,hxy,path,bF,zip',rb⟩ := (read r).mp rU
    obtain ⟨hxx,utt⟩ := (Td_zip_d.subset_l Z hu uu rr zu zip').mp rb
    have restrict {a' n' X z X' : M.Domain} (az : M.IsSetFunctionFromTo J a' n' z)
        (xz : M.IsSetFunctionFromTo J X w z) (ax' : M.MemberSubset a' X)
        {u' : M.Domain} (cut : M.IsRestrictionOf J u' X k) (x' : M.MemberSubset u' X')
        (sub : M.MemberSubset n' k) : M.MemberSubset a' X' := by
      intro m am
      obtain ⟨i,j,ij⟩ := az.1.1 m am
      have inn := az.input_mem_of_pairMember (show M.PairMember J i j a' from ⟨m,ij,am⟩)
      have im := (ds_restrict_iff_l J az xz.1).mpr ax'
      have ij' := (cut.2 i j).mpr ⟨sub i inn,((im.2 i j).mp ⟨m,ij,am⟩).2⟩
      obtain ⟨z',eq,mem⟩ := ij'
      have sm := J.unique ij eq
      exact x' m (sm.symm ▸ mem)
    have aa := restrict af (fn0_function_l K xf) ax hcut hxx mk
    have vv := restrict (fn0_function_l K vf) (fn0_function_l K tf) vt ucut utt nk
    exact path.2.2 n nw s v sf (mod xx yy hxy aa) vf vv
  · intro hit
    obtain ⟨t,path⟩ := gh_play_branch Z pair sp yf hit
    obtain ⟨b,bf,zip⟩ := td_zip_exists_l Z pair xf path.2.1
    exact (tp_zip_branch_l Z pair xf).mpr ⟨t,b,path.2.1,bf,zip,fun s sh sb =>
      (read s).mpr ⟨sh,x,t,y,b,xf,path.2.1,xy,path,bf,zip,sb⟩⟩

#print axioms ordinary_pullback_same_alphabet
end UltimateL.RouteA

