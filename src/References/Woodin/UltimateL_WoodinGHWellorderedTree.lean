import UltimateL_WoodinHODProjection
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable

/-! In ZF, DC restricted to a well-orderable set is a theorem. For a
tree whose finite words inject into an ordinal this suffices for the
usual equivalence between no branch and an ordinal rank, without
assuming DC in L(A,R). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
theorem gh_dc_on_coded_subset {w X D κ h R a : M.Domain} (hw : M.IsOmega w)
    (ord : M.IsOrdinal κ) (inj : M.IsSetInjectionFromTo I h D κ) (xd : M.MemberSubset X D)
    (ax : M.mem a X) (serial : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ Rd_entry_d x y R) :
    ∃ g, Dc_chain_d I w X R a g := by
  obtainₛ (point) F,fn,read := ⟪x ∈ X ↦ y ∈ X | y ∈ X ∧ rd_entry0_sat_l(x,y,R) ∧
    ∃ i ∈ κ, rd_entry0_sat_l(y,i,h) ∧ ∀ z ∈ X, ∀ j ∈ i,
      ¬ (rd_entry0_sat_l(z,j,h) ∧ rd_entry0_sat_l(x,z,R))⟫ using I
  case total =>
    intro x xr
    obtainₛ B,br := ⟪i ∈ κ | ∃ y ∈ X, rd_entry0_sat_l(x,y,R) ∧ rd_entry0_sat_l(y,i,h)⟫
    obtain ⟨y,yr,xy⟩ := serial x xr
    obtain ⟨c,ck,yc⟩ := inj.1.2.2 y (xd y yr)
    obtain ⟨i,ib,least⟩ := KP.mem_minimal_exists_d K ⟨c,(br c).mpr ⟨ck,y,yr,xy,yc⟩⟩
    obtain ⟨ik,z,zr,xz,zi⟩ := (br i).mp ib
    refine ⟨z,zr,xz,i,ik,zi,?_⟩
    rintro s sr j ji ⟨sj,xs⟩
    exact least j ((br j).mpr ⟨ord.transitive i ik j ji,s,sr,xs,sj⟩) ji
  case unique =>
    rintro x _ s z ⟨sr,xs,j,jk,sj,m⟩ ⟨zr,xz,i,ik,zi,mn⟩
    rcases ord.compare_eq_l Z.1 jk ik with same|ji|ij
    · exact inj.2 _ _ _ (same ▸ sj) zi
    · exact (mn s sr j ji ⟨sj,xs⟩).elim
    · exact (m z zr i ij ⟨zi,xz⟩).elim
  obtain ⟨g,gf,gz,gn⟩ := ZFC.iterate_l I Z hw fn ax
  exact ⟨g,gf,gz,fun i j x y succ xi yj => ((read x y).mp (gn i j x y succ xi yj)).2.2.1⟩

-- Local-choice adaptation of YesMetaZFC's TreeWellFounded construction:
-- the arbitrary bad-node subset is prefix-closed before deterministic
-- recursion, so the path starts at the empty word.
include Z in
private theorem pruned_on_code {ω X F T κ h : M.Domain} (hω : M.IsOmega ω)
    (ord : M.IsOrdinal κ) (inj : M.IsSetInjectionFromTo I h F κ)
    (space : Fseq_space_d I ω X F) (tree : Tree_d F T) (ne : ∃ s, M.mem s T)
    (next : ∀ s, M.mem s T → ∃ t, M.mem t T ∧ Step_d I ω s t) :
    ∃ f, M.IsSetFunctionFromTo I f ω X ∧ Branch_d F T f := by
  obtainₛ R, _rel, edges := ⟪s, t ∈ T | Step_d(ω, s, t)⟫ using I
  obtain_dep ⟨e, he, heω⟩ := hω.1.1
  have root := ne.elim fun s hs => tree.2 s hs e ((space e).mpr ⟨e, heω, ds_empty_fun_l I he⟩)
    (fun x hx => (he x hx).elim)
  obtain_dep ⟨H, fn, zero, chain⟩ := gh_dc_on_coded_subset Z hω ord inj tree.1 root
    (fun s hs => (next s hs).imp fun t ht => ⟨ht.1, (edges s t).mpr ⟨hs, ht⟩⟩)
  obtain_dep ⟨f, ff, path⟩ := ds_path_run_l I Z hω (fun s hs => (space s).mp (tree.1 s hs)) fn he zero
    (fun i j s t hj hs ht => ((edges s t).mp (chain i j s t hj hs ht)).2.2)
  refine ⟨f,ff,(tree_branch_l I Z hω space ff).mpr (fun n hn => ?_)⟩
  obtain_dep ⟨s,hs,ns⟩ := fn.2.2 n hn
  exact ⟨s,hs,(ds_restrict_iff_l I (path n s ns).1 ff.1).mpr (path n s ns).2⟩

include Z in
private theorem wf_on_code {ω X F T R κ h : M.Domain} (hω : M.IsOmega ω)
    (ord : M.IsOrdinal κ) (inj : M.IsSetInjectionFromTo I h F κ)
    (space : Fseq_space_d I ω X F) (tree : Tree_d F T) (edges : Edge_d I ω T R)
    (no : ∀ f, M.IsSetFunctionFromTo I f ω X → ¬ Branch_d F T f) : Wf_rel_d T R := by
  classical
  intro Q sub ne
  apply Classical.byContradiction
  intro bad
  have next q (hq : M.mem q Q) : ∃ v, M.mem v Q ∧ Step_d I ω q v := by
    apply Classical.byContradiction
    intro no
    exact bad ⟨q, hq, fun v hv edge => no ⟨v, hv, ((edges.2 q v).mp edge).2.2⟩⟩
  obtain_dep ⟨P, read⟩ := ktree_exists_l (ZF.modelsKP Z) F Q
  have contained s (hs : M.mem s P) : M.mem s T :=
    ((read s).mp hs).2.elim fun q hq => tree.2 q (sub q hq.1) s ((read s).mp hs).1 hq.2
  have pruned s (hs : M.mem s P) : ∃ t, M.mem t P ∧ Step_d I ω s t := by
    obtain_dep ⟨hsF, q, hq, sq⟩ := (read s).mp hs
    obtain_dep ⟨v, hv, qv⟩ := next q hq
    obtain_dep ⟨n, hn, fs⟩ := (space s).mp hsF
    obtain_dep ⟨l, hl, fq⟩ := (space q).mp (tree.1 q (sub q hq))
    obtain_dep ⟨m, hm, fv⟩ := (space v).mp (tree.1 v (sub v hv))
    obtain_dep ⟨succ, qv⟩ := (tree_step_iff_l I Z hω hl hm fq fv).mp qv
    have nl : M.MemberSubset n l := fun i hi => by
      obtain_dep ⟨a, _, value⟩ := fs.2.2 i hi
      exact fq.input_mem_of_pairMember (value.elim fun p hp => ⟨p, hp.1, sq p hp.2⟩)
    have nm : M.mem n m := by
      rcases (hω.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 hn hl with eq | lt | gt
      · exact eq.symm ▸ succ.predecessor_mem
      · exact (succ n).mpr (Or.inl lt)
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) l (nl l gt)).elim
    obtain_dep ⟨u, su, hu⟩ := hω.1.2 n hn
    have um : M.MemberSubset u m := fun i hi => ((su i).mp hi).elim
      (fun hi => (succ i).mpr (Or.inl (nl i hi))) (fun eq => (Z.1.eq_of_same_members i n eq).symm ▸ nm)
    obtainₛ t, rt := ⟪v ↾ u⟫ using I
    have ft := rt.isSetFunctionFromTo fv um
    have st := ds_prefix_mono_l I fs ft.1 ((ds_restrict_iff_l I fs fv.1).mpr
      (fun p hp => qv p (sq p hp))) rt (fun i hi => (su i).mpr (Or.inl hi))
    exact ⟨t, (read t).mpr ⟨(space t).mpr ⟨u, hu, ft⟩, v, hv, (ds_restrict_iff_l I ft fv.1).mp rt⟩,
      (tree_step_iff_l I Z hω hn hu fs ft).mpr ⟨su, st⟩⟩
  have treeP : Tree_d F P := ⟨fun s hs => ((read s).mp hs).1, fun s hs t ht ts => by
    obtain_dep ⟨_, q, hq, sq⟩ := (read s).mp hs
    exact (read t).mpr ⟨ht, q, hq, fun x hx => sq x (ts x hx)⟩⟩
  have neP := ne.imp fun q hq => (read q).mpr ⟨tree.1 q (sub q hq), q, hq, fun _ hx => hx⟩
  obtain_dep ⟨f, ff, branch⟩ := pruned_on_code Z hω ord inj space treeP neP pruned
  exact no f ff (fun s hs sf => contained s (branch s hs sf))

include Z in
theorem gh_wellordered_tree_rank {ω X F T κ h : M.Domain} (hw : M.IsOmega ω)
    (ord : M.IsOrdinal κ) (inj : M.IsSetInjectionFromTo I h F κ)
    (space : Fseq_space_d I ω X F) (tree : Tree_d F T)
    (no : ∀ f, M.IsSetFunctionFromTo I f ω X → ¬ Branch_d F T f) :
    ∃ α H, Cg_rank_d ω X T α H ∧ M.IsSetSurjectiveOnto I H T α := by
  obtain_dep ⟨E, edges⟩ := tree_edges_l I Z ω T
  obtain_dep ⟨α, H, ha, fn, onto, rank⟩ := wr_exists_l I Z
    (wf_on_code Z hw ord inj space tree edges no)
  have decrease s t a b (hs : Rd_entry_d s a H) (ht : Rd_entry_d t b H)
      (step : Tb_step_d ω X s t) : M.mem b a := by
    have hsT := fn.input_mem_of_pairMember hs
    have htT := fn.input_mem_of_pairMember ht
    exact ((rank.2.2 s a hs).2 b).mpr ⟨t, b, htT, (edges.2 s t).mpr
      ⟨hsT, htT, by balance [Iff.mp, tb_step_l, tree.1]⟩, ht, Or.inl rfl⟩
  exact ⟨α, H, ⟨ha, by balance [fn0_of_function_l] , decrease,
    by balance [tb_rank_prefix_l, fn0_of_function_l, ZF.modelsKP]⟩, onto⟩

#print axioms gh_wellordered_tree_rank
end UltimateL.Intro.RankMarker
