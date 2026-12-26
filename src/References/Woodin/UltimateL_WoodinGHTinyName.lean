import UltimateL_WoodinGHTinyWord

/-! One internal natural number determines at most one original code at the first real height. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}
variable {α β c q t Q Y' x' v' : M.Domain}

set_option maxHeartbeats 2500000 in
set_predicate GhTinyName / ghTinyName_m (w k q) in M using Z, Z.1, K, J :=
  ⟪∃ α z p t n s F c, Formula.satisfies_isSuccessor_iff(α,w) ∧
    oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧ oc_seq_sat_l(w,s,p) ∧
    Fn0_d(n,α,s) ∧ Fn0_d(n,w,F) ∧ GhTinyWord(w,s,F) ∧
    oc_seq_sat_l(w,F,c) ∧ oc_pair_sat_l(z,c,k)⟫

theorem gh_tiny_name_unique (hw : M.IsOmega w) (a : GhTinyName Z w k q)
    (b : GhTinyName Z w k Q) : q = Q := by
  obtain ⟨α,z,p,t,n,s,F,c,suc,h,g,seq,fs,ff,word,enc,pair⟩ := a
  obtain ⟨β,y,r,u,m,v,G,i,suc',h',g',seq',fv,fg,word',enc',pair'⟩ := b
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z pair pair'
  obtain rfl := oc_seq_injective_l J Z hw enc enc'
  obtain rfl := ff.domain_eq_l Z.1 fg
  obtain rfl := Z.1.eq_of_same_members α β fun j => (suc j).trans (suc' j).symm
  obtain rfl := gh_tiny_word_inj Z hw ff fs fv word word'
  obtain rfl := oc_seq_unique_l J Z seq seq'
  obtain rfl := oc_pair_unique_l J Z h h'
  exact oc_pair_unique_l J Z g g'

theorem gh_tiny_name (hw : M.IsOmega w) (suc : M.SuccessorOf α w)
    (h : Oc_pair_d J α z t) (g : Oc_pair_d J t p q) (zw : M.mem z w)
    (seq : Oc_seq_d J w s p) (nw : M.mem n w) (fs : M.IsSetFunctionFromTo J s n α) :
    ∃ k, M.mem k w ∧ GhTinyName Z w k q := by
  obtain ⟨F,ff,word⟩ := gh_tiny_word Z hw suc fs
  have fn := fn0_function_l K ff
  have ord : M.IsOrdinalValuedSequence J F n := by
    refine ⟨⟨(hw.isOrdinal K).mem nw,fn.1,?_⟩,fun _ _ _ iv =>
      (hw.isOrdinal K).mem (fn.output_mem_of_pairMember iv)⟩
    intro i
    refine ⟨fun h => ?_,fun ⟨_,iv⟩ => fn.input_mem_of_pairMember iv⟩
    obtain ⟨y,_,iy⟩ := ff.2.1 i h
    exact ⟨y,iy⟩
  obtain ⟨c,enc⟩ := oc_seq_exists_l J Z nw ord
  have cw := oc_seq_natural_l J Z hw fn enc
  obtain ⟨k,pair⟩ := oc_pair_exists_l J Z ((hw.isOrdinal K).mem zw) ((hw.isOrdinal K).mem cw)
  exact ⟨k,oc_pair_natural_l J Z hw zw cw pair,α,z,p,t,n,s,F,c,suc,h,g,seq,
    fn0_of_function_l K fs,ff,word,enc,pair⟩

#print axioms gh_tiny_name_unique
#print axioms gh_tiny_name
end UltimateL.Intro.RankMarker
