import UltimateL_WoodinGHDiagonalSound

/-! Choose the dependent row witnesses as an actual set function
inside the model. The only choice principle used here is internal DC. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative
variable {t q r k v s u m l i o : M.Domain}
variable (hw : M.IsOmega w) (idx : Kc_index_d J w f g)
    (pair : M.IsCartesianProduct J Q w η) (prod : M.IsCartesianProduct J A w Q)
    (fs : Fseq_space_d J w Q F) (hs : Fseq_space_d J w A H)
    (read : ∀ t, M.mem t S ↔ M.mem t H ∧ GhDiagonalWord Z w Q L f g o t)
    (qf : M.IsSetFunctionFromTo J q w A) (qb : Branch_d (M := M) H S q)

include Z in
theorem gh_subword_eq (bf : M.IsSetFunction J b)
    (sf : M.IsSetFunctionFromTo J s n Q) (tf : M.IsSetFunctionFromTo J t n Q)
    (sb : M.MemberSubset s b) (tb : M.MemberSubset t b) : s = t := by
  apply sf.1.1.eq_of_pairMember_iff Z.1 tf.1.1
  intro i v
  constructor
  · rintro ⟨p,iv,ps⟩
    obtain ⟨u,_,iu⟩ := tf.2.2 i (sf.input_mem_of_pairMember ⟨p,iv,ps⟩)
    obtain ⟨q,qu,qt⟩ := iu
    obtain rfl := bf.2 i v u ⟨p,iv,sb p ps⟩ ⟨q,qu,tb q qt⟩
    exact ⟨q,qu,qt⟩
  rintro ⟨p,iv,pt⟩
  obtain ⟨u,_,iu⟩ := sf.2.2 i (tf.input_mem_of_pairMember ⟨p,iv,pt⟩)
  obtain ⟨q,qu,qs⟩ := iu
  obtain rfl := bf.2 i v u ⟨p,iv,tb p pt⟩ ⟨q,qu,sb q qs⟩
  exact ⟨q,qu,qs⟩

set_predicate GhDiagonalRow / ghDiagonalRow_m (w Q F L b x o r v) in M using J, Z.1 :=
  ⟪Formula.satisfies_isLeftFunctionProjection_iff(x,v,w,w) ∧
    (GhEqual(r,o) → GhEqual(v,b)) ∧
    ∀ n ∈ w, Formula.satisfies_isSuccessor_iff(r,n) →
      ∀ s, Formula.satisfies_isFunctionFromTo_iff(s,n,Q) → s ⊆ b →
        ∃ T, rd_entry0_sat_l(s,T,L) ∧ Branch_d(F,T,v)⟫

include hw dc fs in
set_option maxHeartbeats 1400000 in
theorem gh_diagonal_rows (zero : ∀ i, ¬ M.mem i o)
    (bf : M.IsSetFunctionFromTo J b w Q) (left : M.IsLeftFunctionProjection J x b w w)
    (path : ∀ s, M.mem s F → M.MemberSubset s b →
      ∃ T, Rd_entry_d s T L ∧ Tp_projection_d J w w Q F T x) :
    ∃ W B, M.IsFunctionSpace J W w Q ∧ M.IsSetFunctionFromTo J B w W ∧
      ∀ r v, Rd_entry_d r v B → GhDiagonalRow Z w Q F L b x o r v := by
  obtain ⟨W,ws⟩ := ZF.exists_functionSpace Z J w Q
  obtainₛ V,un := ⟪w ∪ W⟫
  obtainₛ D,_rel,read := ⟪r,v ∈ V | GhDiagonalRow(w,Q,F,L,b,x,o,r,v)⟫ using J
  have total r (rw : M.mem r w) : ∃ v, M.mem v W ∧ Rd_entry_d r v D := by
    have rv := (un r).mpr (.inl rw)
    rcases Internal.omega_cases_l K hw rw with empty|⟨n,nw,succ⟩
    · have bw := (ws b).mpr bf
      exact ⟨b,bw,(read r b).mpr ⟨rv,(un b).mpr (.inr bw),left,fun _ => rfl,
        fun i _ su => (empty i su.predecessor_mem).elim⟩⟩
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z hw bf nw
    have sb := (ds_restrict_iff_l J sf bf.1).mp cut
    obtain ⟨T,st,v,vf,branch,proj⟩ := path s ((fs s).mpr ⟨n,nw,sf⟩) sb
    have vw := (ws v).mpr vf
    refine ⟨v,vw,(read r v).mpr ⟨rv,(un v).mpr (.inr vw),proj,
      fun eq => (zero n (eq ▸ succ.predecessor_mem)).elim,?_⟩⟩
    intro m _ su t tf tb
    obtain rfl := succ.predecessor_eq Z.1 ((hw.isOrdinal K).mem nw) su
    obtain rfl := gh_subword_eq Z bf.1 sf tf sb tb
    exact ⟨T,st,branch⟩
  obtain ⟨B,fn,sel⟩ := dc_uniformize_l Z hw dc total
  exact ⟨W,B,ws,fn0_function_l K fn,fun r v h => ((read r v).mp (sel r v h)).2.2⟩

#print axioms gh_subword_eq
#print axioms gh_diagonal_rows
end UltimateL.Intro.RankMarker
