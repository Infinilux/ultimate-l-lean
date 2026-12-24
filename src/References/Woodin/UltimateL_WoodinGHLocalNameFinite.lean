import UltimateL_WoodinGHLocalNameChart

/-! A finite dependency proof of membership in the actual rudimentary
closure, indexed by the internal ranks of a finite labeled node set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLNOpValue / ghLNOpValue_m (C i₀ i₁ i₂ t s x) in M using (ZF.modelsKP Z) :=
  ⟪∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C,
    rd_entry0_sat_l(i₀,a,s) ∧ rd_entry0_sat_l(i₁,b,s) ∧ rd_entry0_sat_l(i₂,c,s) ∧
    (⋁ˡ k ∈ rd_menu_l, num0_sat_l[pc_tag_l k + 2] (t) ∧ rd_graph_sat_l[k] (a,b,c,x))⟫

private set_predicate GhLNOpRow / ghLNOpRow_m (C i₀ i₁ i₂ w W p x) in M using Z,(ZF.modelsKP Z),Z.1 :=
  ⟪∃ t ∈ w, ∃ s ∈ W, kpair0_sat_l(p,t,s) ∧ GhLNOpValue(C,i₀,i₁,i₂,t,s,x)⟫

include Z in
private theorem gh_ln_three_args {w B a b c i₀ i₁ i₂ : M.Domain}
    (hw : M.IsOmega w) (n₀ : Num_d 0 i₀) (n₁ : Num_d 1 i₁) (n₂ : Num_d 2 i₂)
    (ab : M.mem a B) (bb : M.mem b B) (cb : M.mem c B) :
    ∃ n s, M.mem n w ∧ M.IsSetFunctionFromTo J s n B ∧
      Rd_entry_d i₀ a s ∧ Rd_entry_d i₁ b s ∧ Rd_entry_d i₂ c s := by
  obtain ⟨t,nt,st₁⟩ := n₁
  obtain rfl := num_unique_l Z.1 n₀ nt
  obtain ⟨t,nt,st₂⟩ := n₂
  have h₁ : Num_d 1 i₁ := ⟨i₀,n₀,st₁⟩
  obtain rfl := num_unique_l Z.1 h₁ nt
  have h₂ : Num_d 2 i₂ := ⟨i₁,h₁,st₂⟩
  have ow := hw.isOrdinal K
  have h0w := num_mem_l Z.1 hw n₀
  have h1w := num_mem_l Z.1 hw h₁
  have h2w := num_mem_l Z.1 hw h₂
  obtain ⟨n,suc,nw⟩ := hw.1.2 i₂ h2w
  have ef : M.IsSetFunctionFromTo J i₀ i₀ B :=
    ⟨(Structure.IsSequenceOfLength.empty J n₀).2.1,(Structure.IsSequenceOfLength.empty J n₀).2.2,
      fun i hi => (n₀ i hi).elim⟩
  obtain ⟨v,vf,vRd⟩ := Combinatorics.tr_append_l J K (ow.mem h0w) st₁ ef ab
  obtain ⟨u,uf,uRd⟩ := Combinatorics.tr_append_l J K (ow.mem h1w) st₂ vf bb
  obtain ⟨s,sf,sRd⟩ := Combinatorics.tr_append_l J K (ow.mem h2w) suc uf cb
  exact ⟨n,s,nw,sf,(sRd i₀ a).mpr (.inl ((uRd i₀ a).mpr (.inl ((vRd i₀ a).mpr (.inr ⟨rfl,rfl⟩))))),
    (sRd i₁ b).mpr (.inl ((uRd i₁ b).mpr (.inr ⟨rfl,rfl⟩))),
    (sRd i₂ c).mpr (.inr ⟨rfl,rfl⟩)⟩

set_predicate GhLNRankLT / ghLNRankLT_m (F j i) in M :=
  ⟪∃ a b, rd_entry0_sat_l(j,a,F) ∧ rd_entry0_sat_l(i,b,F) ∧ a ∈ b⟫

set_predicate GhLNRankedRow / ghLNRankedRow_m (D C n V F i z) in M using (ZF.modelsKP Z) :=
  ⟪z ∈ D ∨ ∃ i₁ ∈ n, ∃ i₂ ∈ n, ∃ i₃ ∈ n,
    GhLNRankLT(F,i₁,i) ∧ GhLNRankLT(F,i₂,i) ∧ GhLNRankLT(F,i₃,i) ∧
    ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C,
      rd_entry0_sat_l(i₁,a,V) ∧ rd_entry0_sat_l(i₂,b,V) ∧ rd_entry0_sat_l(i₃,c,V) ∧
      (⋁ˡ k ∈ rd_menu_l, rd_graph_sat_l[k] (a,b,c,z))⟫

include Z in
set_option maxHeartbeats 2100000 in
theorem gh_ln_ranked_finite_program {w D C z : M.Domain}
    (hw : M.IsOmega w) (closure : Rd_closure_d D C) (zc : M.mem z C) :
    ∃ n V F j, M.mem n w ∧ Fn0_d n C V ∧ Fn0_d n w F ∧ Rd_entry_d j z V ∧
      ∀ i y, Rd_entry_d i y V → GhLNRankedRow D C n V F i y := by
  obtain ⟨i₀,n₀⟩ := num_exists_l K 0
  obtain ⟨i₁,n₁⟩ := num_exists_l K 1
  obtain ⟨i₂,n₂⟩ := num_exists_l K 2
  obtain ⟨W,words⟩ := ZF.fseq_space_exists_l J Z hw C
  obtainₛ P,prod := ⟪w × W⟫ using J
  obtainₛ D',sub := ⟪p ∈ P | ∃ x ∈ C, GhLNOpRow(C,i₀,i₁,i₂,w,W,p,x)⟫ using J
  obtainₛ B,bf,read := ⟪p ∈ D' ↦ x ∈ C | x ∈ C ∧ GhLNOpRow(C,i₀,i₁,i₂,w,W,p,x)⟫ using J
  case unique =>
    rintro p _ x y ⟨_,t,_,s,ss,ps,hx⟩ ⟨_,t',_,s',_,ps',hy⟩
    obtain ⟨rfl,rfl⟩ := J.injective ps ps'
    obtain ⟨n,_,sf⟩ := (words s).mp ss
    obtain ⟨a,_,b,_,c,_,sa,sb,sc,k,_,kt,hx⟩ := hx
    obtain ⟨a',_,b',_,c',_,sa',sb',sc',k',_,kt',hy⟩ := hy
    obtain rfl := pc_tag_inj_l (Nat.add_right_cancel (num_injective_l K kt kt'))
    obtain rfl := sf.1.2 i₀ a a' sa sa'
    obtain rfl := sf.1.2 i₁ b b' sb sb'
    obtain rfl := sf.1.2 i₂ c c' sc sc'
    exact rd_fun_unique_l Z.1 hx hy
  have rd := rd_closure_spec_l (ZF.models_kpi_l Z) closure
  have hC : Fc_hull_d J w C w B D C := by
    refine ⟨rd.2.1,(fun _ h => h),?_,?_⟩
    · rintro x ⟨_,_,_,_,_,_,_,_,px⟩
      exact bf.output_mem_of_pairMember px
    · intro H inc hc
      obtainₛ HC,meet := ⟪y ∈ H | y ∈ C⟫
      have inc' : M.MemberSubset D HC := fun y yd => (meet y).mpr ⟨inc y yd,rd.2.1 y yd⟩
      have closed : Rd_closed_d HC := by
        intro k a b c ah bh ch x rx
        obtain ⟨aH,aC⟩ := (meet a).mp ah
        obtain ⟨bH,bC⟩ := (meet b).mp bh
        obtain ⟨cH,cC⟩ := (meet c).mp ch
        have xc := rd.1 k a b c aC bC cC x rx
        obtain ⟨n,s,nw,sBoth,sa,sb,sc⟩ := gh_ln_three_args Z hw n₀ n₁ n₂ ah bh ch
        have sC := sBoth.mono_target_l J (fun y h => ((meet y).mp h).2)
        have sH := sBoth.mono_target_l J (fun y h => ((meet y).mp h).1)
        obtain ⟨t,nt⟩ := num_exists_l K (pc_tag_l k+2)
        have tw := num_mem_l Z.1 hw nt
        have sW := (words s).mpr ⟨n,nw,sC⟩
        obtain ⟨p,pt⟩ := J.total t s
        have row : GhLNOpRow C i₀ i₁ i₂ w W p x :=
          ⟨t,tw,s,sW,pt,a,aC,b,bC,c,cC,sa,sb,sc,k,rd_menu_mem_l k,nt,rx⟩
        have pD := (sub p).mpr ⟨(prod p).mpr ⟨t,tw,s,sW,pt⟩,x,xc,row⟩
        have px := (read p x).mpr ⟨pD,xc,row⟩
        exact (meet x).mpr ⟨hc x ⟨n,s,t,p,nw,sH,tw,pt,px⟩,xc⟩
      exact fun y yc => ((meet y).mp (rd.2.2 HC closed inc' y yc)).1
  obtain ⟨E,F₀,finite,zE,ff,rows⟩ := (ZF.fc_hull_proof_iff_l J Z hw bf hC).mp zc
  have eC := ZF.fc_rows_sound_l J Z hw ff rows hC.1 hC.2.2.1
  obtain ⟨n,V,T,Q,nw,vbij,qf,labels⟩ := ZF.fc_rows_label_l J Z hw finite bf rows
  obtain ⟨F,fr,rank⟩ := ZF.exists_compositionFunction Z J vbij.1.1 ff
  obtain ⟨j,_,jz⟩ := vbij.2 z zE
  refine ⟨n,V,F,j,nw,fn0_of_function_l K (vbij.1.1.mono_target_l J eC),fn0_of_function_l K fr,jz,?_⟩
  intro i y iy
  have in' := vbij.1.1.input_mem_of_pairMember iy
  obtain ⟨p,_,ip⟩ := qf.2.2 i in'
  rcases labels i y p iy ip with yd | ⟨ρ,yr,exRow⟩
  · exact .inl yd
  · obtain ⟨n',s,t,_,sf,_,ps,py,prev⟩ := exRow
    obtain ⟨_,_,t',_,s',_,ps',val⟩ := (read p y).mp py
    obtain ⟨rfl,rfl⟩ := J.injective ps ps'
    obtain ⟨a,aC,b,bC,c,cC,sa,sb,sc,k,km,_,rv⟩ := val
    obtain ⟨j₁,j₁n,j₁a⟩ := vbij.2 a (sf.output_mem_of_pairMember sa)
    obtain ⟨j₂,j₂n,j₂b⟩ := vbij.2 b (sf.output_mem_of_pairMember sb)
    obtain ⟨j₃,j₃n,j₃c⟩ := vbij.2 c (sf.output_mem_of_pairMember sc)
    have lower {k a j : M.Domain} (ka : Rd_entry_d k a s) (ja : Rd_entry_d j a V) : GhLNRankLT F j i := by
      obtain ⟨m,mρ,am⟩ := prev k a ka
      exact ⟨m,ρ,(rank j m).mpr ⟨vbij.1.1.input_mem_of_pairMember ja,a,ja,am⟩,
        (rank i ρ).mpr ⟨in',y,iy,yr⟩,mρ⟩
    exact .inr ⟨j₁,j₁n,j₂,j₂n,j₃,j₃n,lower sa j₁a,lower sb j₂b,lower sc j₃c,
      a,aC,b,bC,c,cC,j₁a,j₂b,j₃c,k,km,rv⟩

#print axioms gh_ln_ranked_finite_program
end UltimateL.Intro.RankMarker
