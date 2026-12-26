import ColumnZhuMenuClamp
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

include Z in
theorem vp_menu_clamp_battle {b : Bool} {w δ η F H σ τ f z : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w η F)
    (sub : M.MemberSubset δ η) (sf : M.IsSetFunctionFromTo J σ F η)
    (ff : Fn0_d w δ f) (follow : Gm_follows_d J b w τ f)
    (read : ∀ s a,Rd_entry_d s a τ ↔ M.mem s H ∧ ∃ v,Rd_entry_d s v σ ∧
      ((M.mem v δ ∧ a=v) ∨ (¬ M.mem v δ ∧ a=z))) :
    Gm_follows_d J b w σ f ∨
      ∃ g,Fn0_d w η g ∧ Gm_follows_d J b w σ g ∧
        ∃ n,M.mem n w ∧ Gm_turn_d J b w n ∧
          (∃ v,Rd_entry_d n v g ∧ ¬ M.mem v δ) ∧
          ∀ m,M.mem m n → ∀ a,Rd_entry_d m a g → M.mem a δ := by
  have ffn := fn0_function_l K ff
  have fwide := vp_menu_widen Z ffn sub
  obtain ⟨g,gf,gfol,reply⟩ := arena_battle Z b hw fs sf fwide
  by_cases same : g=f
  · exact .inl (same ▸ gfol)
  obtainₛ D,dr := ⟪n ∈ w | ∃ a b,rd_entry0_sat_l(n,a,f) ∧ rd_entry0_sat_l(n,b,g) ∧
    ¬ a=b⟫
  obtain ⟨j,a,b',jw,ja,jb,diff⟩ := ds_differ_l J Z.1 fwide gf (Ne.symm same)
  obtain ⟨n,nd,least⟩ := (hw.isOrdinal K).wellOrder.least D (fun x xd=>((dr x).mp xd).1)
    ⟨j,(dr j).mpr ⟨jw,a,b',ja,jb,diff⟩⟩
  obtain ⟨nw,u,v,nu,nv,uv0⟩ := (dr n).mp nd
  have uv : u≠v := uv0
  have earlier m (mn : M.mem m n) : ∀ a b',Rd_entry_d m a f → Rd_entry_d m b' g → a=b' := by
    intro a b' ma mb
    apply Classical.byContradiction
    intro h
    have md := (dr m).mpr ⟨(hw.isOrdinal K).transitive n nw m mn,a,b',ma,mb,h⟩
    rcases least m md with eq|nm
    · have eq' := Z.1.eq_of_same_members n m eq
      exact KP.mem_irrefl_d K m (eq' ▸ mn)
    · exact KP.mem_irrefl_d K n (((hw.isOrdinal K).mem nw).transitive m mn n nm)
  have own : Gm_turn_d J b w n := by
    apply Classical.byContradiction
    intro no
    have opp : Gm_turn_d J (!b) w n := by
      cases b
      · exact Classical.byContradiction no
      · exact no
    exact uv (gf.1.2 n u v (reply n nw opp u nu) nv)
  obtain ⟨s,ss,sr,_⟩ := ds_prefix_l J Z hw ffn nw
  obtain ⟨t,tt,tr,_⟩ := ds_prefix_l J Z hw gf nw
  have st : s=t := by
    apply ss.1.1.eq_of_pairMember_iff Z.1 tt.1.1
    intro m a
    constructor
    · intro ma
      obtain ⟨b',_,mb⟩ := tt.2.2 m (ss.input_mem_of_pairMember ma)
      have eq := earlier m (ss.input_mem_of_pairMember ma) a b' ((sr.2 m a).mp ma).2 ((tr.2 m b').mp mb).2
      exact eq.symm ▸ mb
    · intro ma
      obtain ⟨b',_,mb⟩ := ss.2.2 m (tt.input_mem_of_pairMember ma)
      have eq := earlier m (tt.input_mem_of_pairMember ma) b' a ((sr.2 m b').mp mb).2 ((tr.2 m a).mp ma).2
      exact eq ▸ mb
  subst t
  obtain ⟨v',sv',h⟩ := ((read s u).mp (follow n nw own s sr u nu)).2
  have eq := sf.1.2 s v' v sv' (gfol n nw own s tr v nv)
  subst v'
  have notv : ¬ M.mem v δ := by
    rcases h with ⟨_,eq⟩|⟨no,_⟩
    · exact (uv eq).elim
    · exact no
  refine .inr ⟨g,fn0_of_function_l K gf,gfol,n,nw,own,⟨v,nv,notv⟩,fun m mn a ma=>?_⟩
  obtain ⟨b',bd,mb⟩ := ffn.2.2 m ((hw.isOrdinal K).transitive n nw m mn)
  exact earlier m mn b' a mb ma ▸ bd

#print axioms vp_menu_clamp_battle
end UltimateL.RouteCol

