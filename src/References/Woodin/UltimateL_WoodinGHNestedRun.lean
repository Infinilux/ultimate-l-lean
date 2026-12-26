import UltimateL_WoodinGHNestedGap
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

/- For an input layer B=J_b(S) and an argument i<b set p=F_B(i).
The output is placed at F_B(p+2). At a larger argument j, p+2<F_B(j)
because the latter height is a limit. -/
set_predicate GhNestedRun / ghNestedRun_m (S B i) in M using K, Z.1 :=
  ⟪∃ p q r t, GhNestedHeight(B,i,p) ∧ KP.succ0_sat_l(q,p) ∧ KP.succ0_sat_l(r,q) ∧
    GhNestedHeight(B,r,t) ∧ GhClubFit[(rc_value_s ja_op_s)] (S,B,i,t)⟫

set_predicate GhNestedTarget / ghNestedTarget_m (S b z) in M using K :=
  ⟪b ∈ z ∧ ∃ B, Relative.ja_value_sat_l(S,b,B) ∧ (∀ x ∈ B, KP.ord0_sat_l(x) → x ∈ z) ∧
    ∀ i ∈ b, GhClubFit[(rc_value_s ja_op_s)] (S,B,i,z)⟫

include Z in
theorem gh_nested_run_below (tb : M.TransitiveSet B) (oj : M.IsOrdinal j)
    (ij : M.mem i j) (p : GhNestedHeight (M:=M) B j h) (d : GhNestedHeight (M:=M) B h k)
    (old : GhNestedRun (M:=M) S B i) : GhClubFit (rc_value_s ja_op_s) S B i k := by
  obtain ⟨u,v,r,t,hu,vu,rv,ht,D,jd,fit⟩ := old
  have lim := (gh_nested_height_lim Z tb oj p).1
  have uh := gh_nested_height_strict Z tb oj ij hu p
  have vh := Pmax.Prep.succ_mem_limit_l Z lim uh vu
  have rh := Pmax.Prep.succ_mem_limit_l Z lim vh rv
  have tk := gh_nested_height_strict Z tb lim.1 rh ht d
  have ok := (gh_nested_height_lim Z tb lim.1 d).1.1
  obtain ⟨E,je⟩ := ja_value_exists_l S P₀ k
  have sub := ja_mono_l S P₀ (ok.transitive t tk) jd je
  refine ⟨E,je,fun T tr => ?_⟩
  obtain ⟨y,h⟩ := fit T tr
  exact ⟨y,gh_club_cert_mono sub h⟩

variable (hw : M.IsOmega w) (tr : M.TransitiveSet S) (lim : M.IsLimitOrdinal β)
    (wb : M.mem w b) (bk : M.mem b β) (jb : Relative.Ja_value_d S b B)
    (total : ∀ i, M.mem i β → ∃ h, M.mem h β ∧ GhNestedHeight (M:=M) B i h)

include Z hw tr lim wb bk jb total in
set_option maxHeartbeats 1100000 in
theorem gh_nested_run_step (ib : M.mem i b)
    (old : ∀ j, M.mem j i → GhNestedRun (M:=M) S B j) : GhNestedRun (M:=M) S B i := by
  have ob := lim.1.mem bk
  have oi := ob.mem ib
  have tb := ja_transitive_l S P₀ tr jb
  obtain ⟨p,pk,hp⟩ := total i (lim.1.transitive b bk i ib)
  obtain ⟨q,qp⟩ := KP.exists_successor K p
  obtain ⟨r,rq⟩ := KP.exists_successor K q
  have qk := Pmax.Prep.succ_mem_limit_l Z lim pk qp
  have rk := Pmax.Prep.succ_mem_limit_l Z lim qk rq
  obtain ⟨d,_,hd⟩ := total p pk
  obtain ⟨e,_,he⟩ := total q qk
  obtain ⟨t,_,ht⟩ := total r rk
  have low := (gh_nested_height_lim Z tb (lim.1.mem pk) hd).1
  have mid := (gh_nested_height_lim Z tb (lim.1.mem qk) he).1
  have top := (gh_nested_height_lim Z tb (lim.1.mem rk) ht).1
  have de := gh_nested_height_strict Z tb (lim.1.mem qk) qp.predecessor_mem hd he
  have et := gh_nested_height_strict Z tb (lim.1.mem rk) rq.predecessor_mem he ht
  have bd := gh_nested_height_base Z tb ob (ja_ordinal_subset_l P₀ tr ob jb) (lim.1.mem pk) hd
  obtain ⟨D,jd⟩ := ja_value_exists_l S P₀ d
  refine ⟨p,q,r,t,hp,qp,rq,ht,gh_nested_across Z hw tr low (low.1.transitive _ bd _ wb) jd
    mid de top et oi (low.1.transitive _ bd _ ib)
    (ja_mono_l S P₀ (low.1.transitive b bd) jb jd) ?_⟩
  exact fun j ji => gh_nested_run_below Z tb oi ji hp hd (old j ji)

include Z hw tr lim wb bk jb total in
theorem gh_nested_run (ib : M.mem i b) : GhNestedRun (M:=M) S B i := by
  obtainₛ V,cut := ⟪j ∈ b | ¬ GhNestedRun(S,B,j)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨j,jv,first⟩ := KP.mem_minimal_exists_d K ⟨i,(cut i).mpr ⟨ib,no⟩⟩
  obtain ⟨jB,miss⟩ := (cut j).mp jv
  apply miss
  apply gh_nested_run_step Z hw tr lim wb bk jb total jB
  intro u uj
  exact Classical.byContradiction fun h =>
    first u ((cut u).mpr ⟨(lim.1.mem bk).transitive j jB u uj,h⟩) uj

include Z hw tr lim wb bk in
theorem gh_nested_target (lev : Ja_d (M:=M) S β C)
    (ord : ∀ i, M.mem i β ↔ M.mem i C ∧ M.IsOrdinal i)
    (cross : LimitCrossValues_d β C) :
    ∃ z, M.mem z β ∧ GhNestedTarget (M:=M) S b z := by
  obtain ⟨B,jb⟩ := ja_value_exists_l S P₀ b
  have tb := ja_transitive_l S P₀ tr jb
  have bc := ja_mem_l S P₀ bk jb lev.2
  have total i (ik : M.mem i β) := gh_nested_height_ready Z tb lim lev
    (ja_transitive_l S P₀ tr lev.2) ord cross bc ik
  obtain ⟨p,pk,hp⟩ := total b bk
  obtain ⟨z,zk,hz⟩ := total p pk
  have ob := lim.1.mem bk
  have op := lim.1.mem pk
  have bz := gh_nested_height_base Z tb ob (ja_ordinal_subset_l P₀ tr ob jb) op hz
  exact ⟨z,zk,bz,B,jb,(fun x xb ox => gh_nested_height_base Z tb ox (tb x xb) op hz),
    fun i ib => gh_nested_run_below Z tb ob ib hp hz (gh_nested_run Z hw tr lim wb bk jb total ib)⟩

#print axioms gh_nested_run_below
#print axioms gh_nested_run_step
#print axioms gh_nested_run
#print axioms gh_nested_target
end UltimateL.Intro.RankMarker
