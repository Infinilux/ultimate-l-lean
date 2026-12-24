import UltimateL_WoodinSteelSharpRankFiber
/-! Canonical, choice-free labels for one Wadge-rank slice of an ordinal
sequence. Keys are order types of first occurrences, all below inner Theta. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate SharpFirstIndex / sharpFirstIndex_m (F i A) in M using I,Z.1 :=
  ⟪rd_entry0_sat_l(i,A,F) ∧ ∀ j ∈ i, ¬rd_entry0_sat_l(j,A,F)⟫

set_predicate SharpFiberIndex / sharpFiberIndex_m (F G ξ S e i j) in M using I,Z.1 :=
  ⟪∃ A, rd_entry0_sat_l(i,A,F) ∧ rd_entry0_sat_l(A,ξ,G) ∧
    ∃ t ∈ S, SharpFirstIndex(F,t,A) ∧ rd_entry0_sat_l(t,j,e)⟫

set_option maxHeartbeats 3000000 in
theorem ranked_slice_labels {w R θ κ Q G F ξ : M.Domain}
    (real : Baire_d I w R) (th : Theta I R θ) (ok : M.IsOrdinal κ)
    (rw : RankedWadge (D:=M) w R Q θ G) (fn : M.IsSetFunctionFromTo I F κ Q) (xt : M.mem ξ θ) :
    ∃ g, M.IsSetFunctionFromTo I g κ θ ∧ ∀ {i j A B b},
      Rd_entry_d i A F → Rd_entry_d j B F → Rd_entry_d A ξ G → Rd_entry_d B ξ G →
      Rd_entry_d i b g → Rd_entry_d j b g → A=B := by
  obtainₛ S,first := ⟪i ∈ κ | ∃ A, SharpFirstIndex(F,i,A) ∧ rd_entry0_sat_l(A,ξ,G)⟫
  have sK i h := ((first i).mp h).1
  have unique {i j A} (ik : M.mem i κ) (jk : M.mem j κ)
      (p : SharpFirstIndex (M:=M) F i A) (q : SharpFirstIndex (M:=M) F j A) : i=j := by
    rcases ok.compare_eq_l Z.1 ik jk with e|ij|ji
    · exact e
    · exact (q.2 i ij p.1).elim
    · exact (p.2 j ji q.1).elim
  have inj i (si : M.mem i S) j (sj : M.mem j S) A (ia : Rd_entry_d i A F) (ja : Rd_entry_d j A F) : i=j := by
    obtain ⟨ik,X,hX,_⟩ := (first i).mp si
    obtain ⟨jk,Y,hY,_⟩ := (first j).mp sj
    obtain rfl := fn.1.2 i X A hX.1 ia
    obtain rfl := fn.1.2 j Y X hY.1 ja
    exact unique ik jk hX hY
  obtain ⟨η,et,xe⟩ := (gh_theta_limit Z real th).2.2 ξ xt
  obtain ⟨B,bq,br⟩ := rw.2.2.2.1 η et
  have less i (si : M.mem i S) A (ia : Rd_entry_d i A F) : Reduces (M:=M) w R A B := by
    obtain ⟨_,X,hX,xx⟩ := (first i).mp si
    obtain rfl := fn.1.2 i X A hX.1 ia
    exact ((rw.2.2.2.2 X (fn.output_mem_of_pairMember ia) B bq ξ xt η et xx br).mpr xe).1
  obtain ⟨τ,e,small,ord⟩ := wellordered_wadge_slice Z real th ok sK fn rw.1 inj less
  have reps {i A} (ia : Rd_entry_d i A F) (ax : Rd_entry_d A ξ G) :
      ∃ t, M.mem t S ∧ SharpFirstIndex (M:=M) F t A := by
    obtainₛ T,hit := ⟪j ∈ κ | rd_entry0_sat_l(j,A,F)⟫
    obtain ⟨t,tt,min⟩ := KP.mem_minimal_exists_d K ⟨i,(hit i).mpr ⟨fn.input_mem_of_pairMember ia,ia⟩⟩
    obtain ⟨tk,ta⟩ := (hit t).mp tt
    have pr : SharpFirstIndex (M:=M) F t A := ⟨ta,fun j jt ja =>
      min j ((hit j).mpr ⟨ok.transitive t tk j jt,ja⟩) jt⟩
    exact ⟨t,(first t).mpr ⟨tk,A,pr,ax⟩,pr⟩
  have ready {i A} (ia : Rd_entry_d i A F) (ax : Rd_entry_d A ξ G) :
      ∃ j, SharpFiberIndex (M:=M) F G ξ S e i j := by
    obtain ⟨t,ts,rep⟩ := reps ia ax
    obtain ⟨j,_,tj⟩ := ord.2.1.1.1.2.2 t ts
    exact ⟨j,A,ia,ax,t,ts,rep,tj⟩
  have uniq i j k (ij : SharpFiberIndex (M:=M) F G ξ S e i j)
      (ik : SharpFiberIndex (M:=M) F G ξ S e i k) : j=k := by
    obtain ⟨A,ia,_,t,ts,ta,tj⟩ := ij
    obtain ⟨A',ia',_,u,us,ua,uk⟩ := ik
    obtain rfl := fn.1.2 i A A' ia ia'
    obtain rfl := unique (sK t ts) (sK u us) ta ua
    exact ord.2.1.1.1.1.2 t j k tj uk
  obtain ⟨d,dt⟩ := th.2.1.1
  obtainₛ (point) g,gf,read := ⟪i ∈ κ ↦ j ∈ θ | SharpFiberIndex(F,G,ξ,S,e,i,j) ∨
    (j = d ∧ ¬(∃ k, SharpFiberIndex(F,G,ξ,S,e,i,k)))⟫ using I
  case value =>
    intro i _
    by_cases h : ∃ j, SharpFiberIndex (M:=M) F G ξ S e i j
    · obtain ⟨j,ij⟩ := h
      have jt : M.mem j τ := by
        obtain ⟨_,_,_,_,_,_,tj⟩ := ij
        exact ord.2.1.1.1.output_mem_of_pairMember tj
      exact ⟨j,th.1.transitive τ small j jt,.inl ij,fun k t =>
        t.elim (uniq i j k ij) (fun n => (n.2 ⟨j,ij⟩).elim)⟩
    · exact ⟨d,dt,.inr ⟨rfl,h⟩,fun k hk => hk.elim (fun p => (h ⟨k,p⟩).elim) (fun b => b.1.symm)⟩
  refine ⟨g,gf,?_⟩
  intro i j A B b ia jb ax bx ib jb'
  obtain ⟨A',ia',_,t,_,ta,tb⟩ := ((read i b).mp ib).2.resolve_right (fun n => n.2 (ready ia ax))
  obtain ⟨B',jb'',_,u,_,ub,ub'⟩ := ((read j b).mp jb').2.resolve_right (fun n => n.2 (ready jb bx))
  obtain rfl := fn.1.2 i A A' ia ia'
  obtain rfl := fn.1.2 j B B' jb jb''
  obtain rfl := ord.2.1.1.2 t u b tb ub'
  exact fn.1.2 t A B ta.1 ub.1

#print axioms ranked_slice_labels
end UltimateL.Intro.RankMarker.SteelCaseTwo
