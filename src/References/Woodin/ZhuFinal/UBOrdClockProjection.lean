import UBOrdPrefixOutput
import UltimateL_WoodinGHNegativeLiftSystems
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ R U π F L O I p x s k v y n : M.Domain}

include Z in
theorem output_is_actual_prefix (hw : M.IsOmega w)
    (real : Baire_d J w R) (runs : M.IsFunctionSpace J U w γ)
    (clock : Fn0_d F w L)
    (clockLaw : ∀ s k,Rd_entry_d s k L → OrdClockChoice (M:=M) w γ R U π s k)
    (out : OrdPrefixOut (M:=M) w R U π L s v)
    (sk : Rd_entry_d s k L) (xf : Fn0_d w γ x) (sx : M.MemberSubset s x)
    (yr : M.mem y R) (xy : Rd_entry_d x y π) :
    Fn0_d k w v ∧ M.MemberSubset v y := by
  -- Keep the existing public parameter for compatibility.
  have _ := hw
  have _ := real
  obtain ⟨l,lw,sl,vf,a,au,sa,b,br,ab,vb⟩ := out
  obtain rfl := (fn0_function_l K clock).1.2 s k l sk sl
  obtain ⟨n,_,_,_,known,_⟩ := clockLaw s k sk
  have eq := known a au x ((runs x).mpr (fn0_function_l K xf)) sa sx b br y yr ab xy
  refine ⟨vf,fun q qv=>?_⟩
  obtain ⟨i,ik,j,jw,qpair⟩ := vf.1 q qv
  have qb : Rd_entry_d i j b := ⟨q,qpair,vb q qv⟩
  obtain ⟨r,pair,ry⟩ := (eq i ik j jw).mp qb
  exact J.unique qpair pair ▸ ry

include Z in
theorem clock_on_run_cofinal (hw : M.IsOmega w) (real : Baire_d J w R)
    (runs : M.IsFunctionSpace J U w γ) (finite : Fseq_space_d J w γ F)
    (fn : Fn0_d U R π) (cont : OrdContinuous (D:=M) w γ U R π)
    (clock : Fn0_d F w L)
    (clockLaw : ∀ s k,Rd_entry_d s k L → OrdClockChoice (M:=M) w γ R U π s k)
    (xf : Fn0_d w γ x) (nw : M.mem n w) :
    ∃ m s k,M.mem m w ∧ Fn0_d m γ s ∧ M.MemberSubset s x ∧
      Rd_entry_d s k L ∧ M.MemberSubset n k := by
  obtain ⟨m,mw,nm,s,sf,sx,known⟩ := continuous_prefix_known Z hw runs real fn cont xf nw
  obtain ⟨k,kw,sk⟩ := clock.2.1 s ((finite s).mpr ⟨m,mw,fn0_function_l K sf⟩)
  obtain ⟨j,jw,jf,_,_,max⟩ := clockLaw s k sk
  obtain rfl := sf.domain_eq_l Z.1 jf
  exact ⟨m,s,k,mw,sf,sx,sk,max n nw nm known⟩

/-- On an actual run, if one witness has a tree node at every
clock-prefix length, it really witnesses the original projection.
The clock is cofinal by continuity, not an assumed uniform modulus. -/
theorem clock_nodes_imply_projection {q S T b : M.Domain}
    (hw : M.IsOmega w) (real : Baire_d J w R)
    (runs : M.IsFunctionSpace J U w γ) (finite : Fseq_space_d J w γ F)
    (fn : Fn0_d U R π) (cont : OrdContinuous (D:=M) w γ U R π)
    (clock : Fn0_d F w L)
    (clockLaw : ∀ s k,Rd_entry_d s k L → OrdClockChoice (M:=M) w γ R U π s k)
    (out : ∀ s v,Rd_entry_d s v O → OrdPrefixOut (M:=M) w R U π L s v)
    (ofn : Fn0_d F I O)
    (pair : M.IsCartesianProduct J q w p) (space : Fseq_space_d J w q S)
    (tree : Tree_d S T) (xf : Fn0_d w γ x) (yr : M.mem y R) (xy : Rd_entry_d x y π)
    (bf : Fn0_d w p b)
    (legal : ∀ n s k v,M.mem n w → Fn0_d n γ s → M.MemberSubset s x →
      Rd_entry_d s k L → Rd_entry_d s v O →
      ∃ r z,Fn0_d k p r ∧ M.MemberSubset r b ∧
        M.mem z T ∧ Fn0_d k q z ∧ Td_zip_d v r z) :
    Tp_projection_d J w w q S T y := by
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  obtain ⟨z,zf,zip⟩ := td_zip_exists_l Z pair yf bf
  refine (tp_zip_branch_l Z pair yf).mpr ⟨b,z,bf,zf,zip,?_⟩
  refine (tree_branch_l J Z hw space (fn0_function_l K zf)).mpr ?_
  intro n nw
  obtain ⟨m,s,k,mw,sf,sx,sk,nk⟩ := clock_on_run_cofinal Z hw real runs finite fn cont clock clockLaw xf nw
  obtain ⟨v,_,sv⟩ := ofn.2.1 s ((finite s).mpr ⟨m,mw,fn0_function_l K sf⟩)
  obtain ⟨vf,vy⟩ := output_is_actual_prefix Z hw real runs clock clockLaw (out s v sv) sk xf sx yr xy
  obtain ⟨r,t,rf,rb,tt,tf,tzip⟩ := legal m s k v mw sf sx sk sv
  have tz := (Td_zip_d.subset_l Z vf rf tf tzip zip).mpr ⟨vy,rb⟩
  have tc := (ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K zf).1).mpr tz
  obtain ⟨u,uf,uc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K zf) nw
  have ut := ds_prefix_mono_l J uf (fn0_function_l K tf).1 uc tc nk
  exact ⟨u,tree.2 t tt u ((space u).mpr ⟨n,nw,uf⟩) ut,uc⟩

#print axioms output_is_actual_prefix
#print axioms clock_on_run_cofinal
#print axioms clock_nodes_imply_projection
end UltimateL.HODSeat.UBScaleSource
