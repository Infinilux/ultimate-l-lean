import UltimateL_WoodinSteelFullHeightSeed
import UltimateL_WoodinSteelMixedSeedCandidate

/-! At the full moved height, both the supported node and checked negative
tree refer to the very same moved tree, not only to a bounded high trace. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem steel_full_height_finite_candidate {w δ κ L X R A V Y S B i κ' Q T Q' T' ℓ s a b D F pool A₀ : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ')
    (iQ : Rd_entry_d Q Q' i) (iT : Rd_entry_d T T' i)
    (words : Fseq_space_d I w Q' A₀) (tree : Tree_d A₀ T')
    (space : Fseq_space_d I w κ' D) (family : Es_family_d I i κ κ' D F)
    (good : CompletePool (M:=M) w κ pool)
    (ℓw : M.mem ℓ w) (fs : Fn0_d ℓ w s) (fa : Fn0_d ℓ κ' a) (fb : Fn0_d ℓ Q' b)
    (bt : M.mem b T') (zz : Td_zip_d s a b) :
    ∃ t, Fn0_d ℓ pool t ∧ Rq_candidate_d w κ Q T s t ∧
      (∀ n u, Rd_entry_d n u t ↔ M.mem n ℓ ∧ ∃ d, Fn0_d n κ' d ∧ M.MemberSubset d a ∧ Rd_entry_d d u F) ∧
      (∀ n u, Rd_entry_d n u t → ∀ A', M.mem A' u → ∀ z, M.mem z A' → Fn0_d n κ z) := by
  let K := ZF.modelsKP Z
  have ow := hw.isOrdinal K
  obtain ⟨_,_,_,_,em,_,_⟩ := strong.models
  have wκ := ed_critical_omega_l I Z hw strong.embedding (v_transitive_l I rank) strong.transitive strong.critical
  have wk := (ed_member_l I Z hw strong.embedding (v_transitive_l I rank) strong.transitive
    (strong.critical.fixed w wκ) strong.critical.image).mp wκ
  have kY := em.1.1.output_mem_of_pairMember strong.critical.image
  obtain ⟨sub,G,allF,gY⟩ := steel_full_native_seed_spaces Z hw strong kY space
  obtain ⟨U,ran⟩ := ZF.exists_range_of_setFunction Z I family.1 family.2.1
  have typed {n d u} (fd : Fn0_d n κ' d) (du : Rd_entry_d d u F) :
      ∃ X₀, Rq_words_d n κ X₀ ∧ FilterZF.Maximal_d (ℳ:=M) X₀ u ∧ Ed_complete_d κ X₀ u := by
    obtain ⟨m,X₀,fm,ws,_,ul,cp⟩ := es_family_ultra_l I Z hw rank lim strong.embedding strong.transitive
      strong.critical (fun _ h => h) space sub family du
    have mn := fm.domain_eq_l Z.1 fd
    exact mn ▸ ⟨X₀,ws,ul,cp⟩
  have inside : M.MemberSubset U pool := by
    intro u uU
    obtain ⟨d,du⟩ := (ran u).mp uU
    obtain ⟨n,nw,fn⟩ := (space d).mp ((family.2.2 d u).mp du).1
    obtain ⟨X₀,ws,ul,cp⟩ := typed (fn0_of_function_l K fn) du
    exact (good u).mpr ⟨n,X₀,nw,ws,ul,cp⟩
  let af := fn0_function_l K fa
  let sf := fn0_function_l K fs
  let bf := fn0_function_l K fb
  obtain ⟨h,hf,acut,_⟩ := ds_extend_l I Z hw ℓw af wk
  obtain ⟨t₀,tF,read,coh,_⟩ := tower_along_branch Z hw rank lim strong.embedding strong.transitive
    strong.critical (fun _ h => h) space sub allF gY family ran (fn0_of_function_l K hf)
  obtain ⟨t,tc⟩ := ZF.exists_restriction Z I t₀ ℓ
  have tf := tc.isSetFunctionFromTo (fn0_function_l K (tF.mono_target_l inside)) (ow.transitive.memberSubset ℓw)
  have rows n u : Rd_entry_d n u t ↔ M.mem n ℓ ∧ ∃ d, Fn0_d n κ' d ∧ M.MemberSubset d a ∧ Rd_entry_d d u F := by
    refine (tc.2 n u).trans ⟨?_,?_⟩
    · rintro ⟨nl,nu⟩
      obtain ⟨_,d,fd,dh,du⟩ := (read n u).mp nu
      let df := fn0_function_l K fd
      exact ⟨nl,d,fd,ds_prefix_mono_l I df af.1 ((ds_restrict_iff_l I df hf.1).mpr dh) acut
        ((ow.mem ℓw).transitive.memberSubset nl),du⟩
    · rintro ⟨nl,d,fd,da,du⟩
      have ah := (ds_restrict_iff_l I af hf.1).mp acut
      exact ⟨nl,(read n u).mpr ⟨ow.transitive ℓ ℓw n nl,d,fd,fun t ht => ah t (da t ht),du⟩⟩
  refine ⟨t,fn0_of_function_l K tf,⟨?_,fun n m u v nu mv =>
    coh n m u v ((tc.2 n u).mp nu).2 ((tc.2 m v).mp mv).2⟩,rows,?_⟩
  · intro n u nu
    obtain ⟨nl,d,fd,da,du⟩ := (rows n u).mp nu
    have nw := ow.transitive ℓ ℓw n nl
    have nℓ := (ow.mem ℓw).transitive.memberSubset nl
    obtain ⟨s',sc⟩ := ZF.exists_restriction Z I s n
    obtain ⟨b',bc⟩ := ZF.exists_restriction Z I b n
    let sf' := sc.isSetFunctionFromTo sf nℓ
    let bf' := bc.isSetFunctionFromTo bf nℓ
    have ss := (ds_restrict_iff_l I sf' sf.1).mp sc
    have zz' := zz.restrict_l Z sc ((ds_restrict_iff_l I (fn0_function_l K fd) af.1).mpr da) bc
    have fb' := fn0_of_function_l K bf'
    have b't := tree.2 b bt b' ((words b').mpr ⟨n,nw,bf'⟩) ((ds_restrict_iff_l I bf' bf.1).mp bc)
    obtain ⟨X₀,E,xx,eu,sec⟩ := steel_moved_tree_node_concentrates Z hw rank lim strong iQ iT space family
      nw (fn0_of_function_l K sf') fd du fb' b't zz'
    exact ⟨E,u,X₀,s',nu,eu,xx,fn0_of_function_l K sf',ss,sec⟩
  · intro n u nu A' au z za
    obtain ⟨_,d,fd,_,du⟩ := (rows n u).mp nu
    obtain ⟨X₀,ws,ul,_⟩ := typed fd du
    exact (ws z).mp (ul.1.1 A' au z za)


include Z in
theorem steel_actual_full_height_window {w δ κ L X R A V Y S B i κ' Q T Q' T' U pool D : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ')
    (wδ : M.mem w δ) (κδ : M.mem κ δ) (iQ : Rd_entry_d Q Q' i) (iT : Rd_entry_d T T' i)
    (words : Fseq_space_d I w Q' D) (tree : Tree_d D T')
    (good : CompletePool (M:=M) w κ pool)
    (pointwise : ∀ b, M.mem b U ↔ ∃ a, M.mem a pool ∧ Rd_entry_d a b i) :
    ∃ F, PositiveWindow (M:=M) w κ' Q' T' κ' Q' T' U F i := by
  let K := ZF.modelsKP Z
  have pX := complete_pool_rank Z hw wδ lim rank κδ good
  obtain ⟨D₀,sF⟩ := ZF.fseq_space_exists_l I Z hw κ'
  obtain ⟨_,_,_,_,em,_,_⟩ := strong.models
  obtain ⟨sub,G,allF,gY⟩ := steel_full_native_seed_spaces Z hw strong
    (em.1.1.output_mem_of_pairMember strong.critical.image) sF
  obtain ⟨F,fam⟩ := es_family_exists_l I Z hw sF i κ
  have im := strong.models
  obtain ⟨_,_,_,_,em,_,_⟩ := im
  refine ⟨F,fam.1.2,em.1.1.1.2,?_,?_⟩
  · intro f ff
    obtain ⟨U₀,ran⟩ := ZF.exists_range_of_setFunction Z I fam.1 fam.2.1
    have into : M.MemberSubset U₀ pool := by
      intro u uU
      obtain ⟨a,au⟩ := (ran u).mp uU
      obtain ⟨n,D₁,fa,ws,_,ul,cp⟩ := es_family_ultra_l I Z hw rank lim strong.embedding strong.transitive
        strong.critical (fun _ h => h) sF sub fam au
      obtain ⟨m,mw,fma⟩ := (sF a).mp ((fam.2.2 a u).mp au).1
      have eq := fa.domain_eq_l Z.1 (fn0_of_function_l K fma)
      exact (good u).mpr ⟨n,D₁,eq.symm ▸ mw,ws,ul,cp⟩
    obtain ⟨t,ft,rows,_,cc⟩ := tower_along_branch Z hw rank lim strong.embedding strong.transitive
      strong.critical (fun _ h => h) sF sub allF gY fam ran ff
    have ft₀ := ft.mono_target_l into
    obtain ⟨t',it,cc'⟩ := steel_window_moves_complete_tower Z hw rank lim strong pX ft₀ cc
    obtain ⟨read,_⟩ := steel_window_tower_rows Z hw rank strong pX ft₀ it
    refine ⟨t',cc',?_⟩
    rintro n v nw ⟨a,u,fa,af,au,uv⟩
    exact (read n v).mpr ⟨u,(rows n u).mpr ⟨nw,a,fa,af,au⟩,uv⟩
  · intro l s a b lw fs fa fb bt zz
    obtain ⟨t,ft,cand,rows,typed⟩ := steel_full_height_finite_candidate Z hw rank lim strong iQ iT words tree
      sF fam good lw fs fa fb bt zz
    obtain ⟨t',_,moved,ca,read⟩ := steel_window_finite_candidate_image Z hw rank lim strong lw fs pX ft
      iQ iT pointwise ⟨cand,typed⟩
    refine ⟨t',moved,ca,?_⟩
    intro n v nv
    obtain ⟨u,nu,uv⟩ := (read n v).mp nv
    obtain ⟨_,d,fd,da,du⟩ := (rows n u).mp nu
    exact ⟨d,u,fd,da,du,uv⟩

include Z in
theorem steel_projection_gives_through {w P Q D T x : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct I Q w P) (ws : Fseq_space_d I w Q D)
    (fx : Fn0_d w w x) (pos : Tp_projection_d I w w Q D T x) : ∃ f, Through (M:=M) w P Q T x f := by
  let K := ZF.modelsKP Z
  obtain ⟨f,b,ff,fb,zip,br⟩ := (tp_zip_branch_l Z pair fx).mp pos
  let rf := fn0_function_l K fx
  let yf := fn0_function_l K ff
  let bf := fn0_function_l K fb
  refine ⟨f,fx,ff,fun n nw => ?_⟩
  have bound := (hw.isOrdinal K).transitive.memberSubset nw
  obtain ⟨t,bt,tc⟩ := (tree_branch_l I Z hw ws bf).mp br n nw
  obtain ⟨a,rf₁,rc,_⟩ := ds_prefix_l I Z hw rf nw
  obtain ⟨v,yf₁,yc,_⟩ := ds_prefix_l I Z hw yf nw
  exact ⟨a,v,t,fn0_of_function_l K rf₁,(ds_restrict_iff_l I rf₁ rf.1).mp rc,
    fn0_of_function_l K yf₁,(ds_restrict_iff_l I yf₁ yf.1).mp yc,bt,
    fn0_of_function_l K (tc.isSetFunctionFromTo bf bound),zip.restrict_l Z rc yc tc⟩

#print axioms steel_actual_full_height_window
#print axioms steel_projection_gives_through
#print axioms steel_full_height_finite_candidate
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
