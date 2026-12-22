import UltimateL_WoodinSteelPositiveSeedRows
import UltimateL_WoodinSteelRawThreadDescent
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionTransfer

/-! A ground, numbering-free attempt to descend representatives along
the copied seed family. Its rank bars even branches added by arbitrary
further forcing; joint completeness is used only in the ground. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate SeedAt / seedAt_m (H F i a n v) in M :=
  ⟪∃ s u, Fn0_d(n,H,s) ∧ s ⊆ a ∧ rd_entry0_sat_l(s,u,F) ∧ rd_entry0_sat_l(u,v,i)⟫

set_predicate AttemptCell / attemptCell_m (H P F i θ a q) in M using Z.1 :=
  ⟪(∀ n g, rd_entry0_sat_l(n,g,q) → (∃ X, Rq_words_d(n,P,X) ∧ Fn0_d(X,θ,g)) ∧
    ∃ v A, SeedAt(H,F,i,a,n,v) ∧ A ∈ v) ∧
    ∀ n m f g, KP.succ0_sat_l(m,n) → rd_entry0_sat_l(n,f,q) → rd_entry0_sat_l(m,g,q) →
      ∃ v A, SeedAt(H,F,i,a,m,v) ∧ A ∈ v ∧ ∀ t ∈ A, Rq_drop_at_d(n,P,θ,f,g,t)⟫

set_predicate AttemptWord / attemptWord_m (w H P F i θ R b) in M using Z.1 :=
  ⟪∃ l ∈ w, ∃ a q, Fn0_d(l,H,a) ∧ Fn0_d(l,R,q) ∧ Td_zip_d(a,q,b) ∧ AttemptCell(H,P,F,i,θ,a,q)⟫

include C in
theorem steel_seed_attempt_rank {w H P F i θ R Y D : M.Domain} (hw : M.IsOmega w)
    (pair : M.IsCartesianProduct I Y H R) (words : Fseq_space_d I w Y D)
    (positive : ∀ f, Fn0_d w H f → ∃ T, Rq_thread_complete_d w P T ∧
      ∀ n v, M.mem n w → SeedAt (M:=M) H F i f n v → Rd_entry_d n v T) :
    ∃ S β r, Tree_d D S ∧ Cg_rank_d w Y S β r ∧ ∀ b, M.mem b S ↔ M.mem b D ∧
      ∀ b₀, M.mem b₀ D → M.MemberSubset b₀ b → AttemptWord (M:=M) w H P F i θ R b₀ := by
  let hZF := Z
  obtainₛ S,cut := ⟪b ∈ D | ∀ b₀ ∈ D, b₀ ⊆ b → AttemptWord(w,H,P,F,i,θ,R,b₀)⟫
  have tree : Tree_d D S := ⟨fun b hb => ((cut b).mp hb).1,fun b hb a ad ab =>
    (cut a).mpr ⟨ad,fun p pd pa => ((cut b).mp hb).2 p pd (fun t ht => ab t (pa t ht))⟩⟩
  have no (b : M.Domain) (fb : M.IsSetFunctionFromTo I b w Y) (br : Branch_d D S b) : False := by
    let K := ZF.modelsKP Z
    have ow := hw.isOrdinal K
    obtain ⟨j,k,fj,fk,read⟩ := cl_pair_maps_l Z pair
    obtain ⟨f,ff,lf⟩ := ZF.fseq_compose_l I Z fj fb
    obtain ⟨q,fq,lq⟩ := ZF.fseq_compose_l I Z fk fb
    have zip := td_zip_of_recode_l Z pair fj fk read fb lf lq
    obtain ⟨T,cc,row⟩ := positive f (fn0_of_function_l K ff)
    have stage l (lw : M.mem l w) : ∃ a h, M.MemberSubset a f ∧ M.IsRestrictionOf I h q l ∧
        AttemptCell (M:=M) H P F i θ a h := by
      obtain ⟨t,ts,ct⟩ := (tree_branch_l I Z hw words fb).mp br l lw
      have td := tree.1 t ts
      have ft := ct.isSetFunctionFromTo fb (ow.transitive.memberSubset lw)
      obtain ⟨m,_,a,h,fa,fh,z,cell⟩ := ((cut t).mp ts).2 t td (fun _ z => z)
      obtain rfl := z.length_l Z fa fh (fn0_of_function_l K ft)
      obtain ⟨af,hq⟩ := (z.subset_l Z fa fh (fn0_of_function_l K ft) zip).mp
        ((ds_restrict_iff_l I ft fb.1).mp ct)
      exact ⟨a,h,af,(ds_restrict_iff_l I (fn0_function_l K fh) fq.1).mpr hq,cell⟩
    have select {a n v} (af : M.MemberSubset a f) (nw : M.mem n w) (hit : SeedAt (M:=M) H F i a n v) :=
      row n v nw (by obtain ⟨s,u,fs,sa,su,uv⟩ := hit; exact ⟨s,u,fs,fun t ht => af t (sa t ht),su,uv⟩)
    have desc : Rq_desc_reps_d w P θ T R q := by
      refine ⟨fn0_of_function_l K fq,?_,?_⟩
      · intro n g ng
        have nw := fq.input_mem_of_pairMember ng
        obtain ⟨l,sl,lw⟩ := hw.1.2 n nw
        obtain ⟨a,h,_,ch,cell⟩ := stage l lw
        exact (cell.1 n g ((ch.2 n g).mpr ⟨sl.predecessor_mem,ng⟩)).1
      · intro n m g g' sm ng mg
        have mw := fq.input_mem_of_pairMember mg
        obtain ⟨l,sl,lw⟩ := hw.1.2 m mw
        obtain ⟨a,h,af,ch,cell⟩ := stage l lw
        have nl := ((ow.mem lw).transitive m sl.predecessor_mem) n sm.predecessor_mem
        obtain ⟨v,A,hit,av,drop⟩ := cell.2 n m g g' sm ((ch.2 n g).mpr ⟨nl,ng⟩)
          ((ch.2 m g').mpr ⟨sl.predecessor_mem,mg⟩)
        exact ⟨v,A,select af mw hit,av,drop⟩
    apply (steel_descent_excludes_raw_thread Z C hw desc ?_) cc
    intro n nw _
    obtain ⟨g,_,ng⟩ := fq.2.2 n nw
    obtain ⟨l,sl,lw⟩ := hw.1.2 n nw
    obtain ⟨a,h,af,ch,cell⟩ := stage l lw
    obtain ⟨v,A,hit,av⟩ := (cell.1 n g ((ch.2 n g).mpr ⟨sl.predecessor_mem,ng⟩)).2
    exact ⟨v,A,select af nw hit,av⟩
  obtain ⟨β,r,rank⟩ := tree_rank_l Z hw (ZFC.dc_l I C hw) words tree no
  exact ⟨S,β,r,tree,rank,cut⟩

#print axioms steel_seed_attempt_rank
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
