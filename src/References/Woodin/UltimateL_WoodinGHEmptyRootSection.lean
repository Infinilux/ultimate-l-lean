import UltimateL_WoodinGHRankedNameTree

/-! The named witnesses equal to the old empty set form an actual OD
section. For a checked name, emptiness of its decoded root is a safety
condition: a single predecessor is detected in a finite prefix. Other
vertices of the name need not disappear. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhRootWordBit / ghRootWordBit_m (f g q i j) in M :=
  ⟪∃ k l d a, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ∧
    rd_entry0_sat_l(k,l,q) ∧ kpair0_sat_l(l,d,a) ∧ HCGuardPositive(k,d)⟫

set_predicate GhRootWordEmpty / ghRootWordEmpty_m (z f g q) in M using Z.1 :=
  ⟪∀ i, ¬ Formula.satisfies_extensionalEq_iff_eq(i,z) →
    GhRootWordBit(f,g,q,i,i) → ¬ GhRootWordBit(f,g,q,i,z)⟫

set_predicate GhRootPruned / ghRootPruned_m (z f g T S) in M using Z.1 :=
  ⟪∀ q, q ∈ S ↔ q ∈ T ∧ GhRootWordEmpty(z,f,g,q)⟫

private theorem gh_root_entry_mono {s q k l : M.Domain}
    (sub : M.MemberSubset s q) (h : Rd_entry_d k l s) : Rd_entry_d k l q := by
  obtain ⟨p,pl,ps⟩ := h
  exact ⟨p,pl,sub p ps⟩

private theorem gh_root_word_mono {z f g s q : M.Domain}
    (sub : M.MemberSubset s q) (h : GhRootWordEmpty z f g q) :
    GhRootWordEmpty z f g s := by
  rintro i ne ⟨k,l,d,a,ki,kj,kl,ld,yes⟩ ⟨m,u,v,b,mi,mz,mu,uh,ok⟩
  exact h i ne ⟨k,l,d,a,ki,kj,gh_root_entry_mono sub kl,ld,yes⟩
    ⟨m,u,v,b,mi,mz,gh_root_entry_mono sub mu,uh,ok⟩

private theorem gh_root_word_bit_iff {w q b f g i j : M.Domain}
    (left : M.IsLeftFunctionProjection J b q w w) :
    GhRootWordBit f g q i j ↔ Kc_bit_d f g b i j := by
  refine ⟨?_,?_⟩
  · rintro ⟨k,l,d,a,ki,kj,kl,ld,yes⟩
    exact kc_bit_rows_l.mpr ⟨k,ki,kj,d,yes,(left.2 k d).mpr ⟨l,a,kl,ld⟩⟩
  · intro h
    obtain ⟨k,ki,kj,d,yes,kd⟩ := kc_bit_rows_l.mp h
    obtain ⟨l,a,kl,ld⟩ := (left.2 k d).mp kd
    exact ⟨k,l,d,a,ki,kj,kl,ld,yes⟩

private theorem gh_root_prune_projection {w Q G T S z f g : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w Q G)
    (read : GhRootPruned z f g T S) (b : M.Domain) :
    Tp_projection_d J w w Q G S b ↔
      Tp_projection_d J w w Q G T b ∧
        (∀ i, i ≠ z → Kc_bit_d f g b i i → ¬ Kc_bit_d f g b i z) := by
  constructor
  · rintro ⟨q,qf,qb,lp⟩
    refine ⟨⟨q,qf,fun s sf sub => ((read s).mp (qb s sf sub)).1,lp⟩,?_⟩
    intro i ne ia iz
    obtain ⟨k,l,d,a,ki,kj,kl,ld,yes⟩ :=
      (gh_root_word_bit_iff Z lp).mpr ia
    obtain ⟨m,u,h,c,mi,mz,mu,uh,ok⟩ :=
      (gh_root_word_bit_iff Z lp).mpr iz
    let selected := [(k,l),(m,u)]
    have votes : ∀ e ∈ selected, Rd_entry_d e.1 e.2 q := by
      intro e he
      simp [selected] at he
      rcases he with rfl | rfl
      · exact kl
      · exact mu
    obtain ⟨s,ss,_,all⟩ := branch_prefix_contains_reads Z hw space qf qb selected votes
    exact ((read s).mp ss).2 i ne
      ⟨k,l,d,a,ki,kj,all (k,l) (by simp [selected]),ld,yes⟩
      ⟨m,u,h,c,mi,mz,all (m,u) (by simp [selected]),uh,ok⟩
  · rintro ⟨⟨q,qf,qb,lp⟩,good⟩
    have word : GhRootWordEmpty z f g q := by
      intro i ne ia iz
      exact good i ne ((gh_root_word_bit_iff Z lp).mp ia)
        ((gh_root_word_bit_iff Z lp).mp iz)
    exact ⟨q,qf,fun s sf sub => (read s).mpr ⟨qb s sf sub,gh_root_word_mono sub word⟩,lp⟩

private theorem gh_root_empty_of_checked_name {w z f g b x : M.Domain}
    (empty : ∀ a, ¬ M.mem a z) (zw : M.mem z w)
    (idx : Kc_index_d J w f g) (name : Kh_name_d w z f g b x) :
    (∀ i, i ≠ z → Kc_bit_d f g b i i → ¬ Kc_bit_d f g b i z) ↔ x = z := by
  obtain ⟨D,Y,F,sub,diag,root,tr,fn,onto,injection,rootx,edges⟩ := name
  have mf := fn0_function_l K fn
  have xY := mf.output_mem_of_pairMember rootx
  have rb := (diag z zw).mp root
  constructor
  · intro good
    apply Z.1.eq_of_same_members
    intro a
    refine ⟨?_,fun az => (empty a az).elim⟩
    intro ax
    have aY := tr x xY a ax
    obtain ⟨i,id,ifn⟩ := onto a aY
    have actual := (edges i id z root a aY x xY ifn rootx).mpr ax
    exact (good i actual.2.2.1 actual.1 actual.2.2.2).elim
  · intro eq i ne ib iz
    obtain ⟨k,ki,kj,_,_,_⟩ := kc_bit_rows_l.mp ib
    have iw := ((idx.read k i i).mp ⟨ki,kj⟩).1
    have id := (diag i iw).mpr ib
    obtain ⟨a,aY,ia⟩ := mf.2.2 i id
    exact empty a (eq ▸ ((edges i id z root a aY x xY ia rootx).mp ⟨ib,rb,ne,iz⟩))

include Z in
private theorem gh_root_pruned_od {w z f g T S : M.Domain} (hw : M.IsOmega w)
    (oz : Od_d z) (of : Od_d f) (og : Od_d g) (ot : Od_d T)
    (read : GhRootPruned z f g T S) : Od_d S := by
  let ψ : UnarySchema 4 :=
    ⟨closedₛ ghRootPruned_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [z,f,g,T].get i,fun _ => w⟩
  apply (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
  refine ob_closed_l Z w ψ ρ
    (Fin.cases (ob_of_od_l Z w oz) (Fin.cases (ob_of_od_l Z w of)
      (Fin.cases (ob_of_od_l Z w og) (Fin.cases (ob_of_od_l Z w ot) (fun k => k.elim0))))) ?_
  intro U
  have r : ψ.denote ρ U ↔ GhRootPruned z f g T U := by
    simp only [ψ,schema_read,ghRootPruned_sat_l Z]
    rfl
  exact r.trans ⟨fun h => Z.1.eq_of_same_members U S (fun q => (h q).trans (read q).symm),
    fun eq => eq.symm ▸ read⟩

set_option maxHeartbeats 650000 in
/-- A genuinely witness-dependent instance of GhNamedTrees. Here the
fixed counted parameter is the empty set, while the real name ranges
over all actual real names, including those with extra vertices. -/
theorem gh_actual_empty_root_section {w z f g : H.Domain} {R E : M.Domain}
    (real : Baire_d J w.val R)
    (hz : ∀ a, ¬ H.mem a z) (zw : H.mem z w) (idx : Kc_index_d I w f g) :
    ∃ κ P G T : M.Domain, M.IsOrdinal κ ∧ M.IsCartesianProduct J P w.val κ ∧
      Fseq_space_d J w.val P G ∧ Tree_d G T ∧ Od_d T ∧
      ∀ b, Tp_projection_d J w.val w.val P G T b ↔
        GhNamedSection w.val z.val f.val g.val R E (.equal (n := 2) 0 1) (fun _ => z.val) b := by
  let e := ghHodIncl Z
  obtain ⟨u,hu⟩ := ZF.exists_omega W
  have up := image_omega_kp_l e.map e.inj e.full W K hu
  have uw : u = w := Subtype.ext (up.eq_l Z.1 real.1)
  have idx' := idx.image_l W Z e.map e.inj e.full (uw ▸ hu)
  have empty : ∀ a, ¬ M.mem a z.val := fun a h =>
    ((e.full z a).mp h).elim (fun u hu => hz u hu.1)
  obtain ⟨κ,P,G,T,ord,prod,space,tree,od,base⟩ := gh_ranked_od_name_tree Z real zw idx
  obtainₛ S,read := ⟪q ∈ T | GhRootWordEmpty(z.val,f.val,g.val,q)⟫
  have pru : GhRootPruned z.val f.val g.val T S := read
  have st : Tree_d G S := ⟨fun q qs => tree.1 q ((pru q).mp qs).1,fun q qs r rg sub =>
    (pru r).mpr ⟨tree.2 q ((pru q).mp qs).1 r rg sub,gh_root_word_mono sub ((pru q).mp qs).2⟩⟩
  refine ⟨κ,P,G,S,ord,prod,space,st,gh_root_pruned_od Z real.1 (hod_od_l z.property)
    (hod_od_l f.property) (hod_od_l g.property) od pru,?_⟩
  intro b
  refine (gh_root_prune_projection Z real.1 space pru b).trans
    ((and_congr_left' (base b)).trans ?_)
  constructor
  · rintro ⟨⟨br,x,_,name⟩,good⟩
    exact ⟨br,x,name,(gh_root_empty_of_checked_name Z empty zw idx' name).mp good⟩
  · rintro ⟨br,x,name,eq⟩
    have good := (gh_root_empty_of_checked_name Z empty zw idx' name).mpr eq
    obtain ⟨D,U,F,c⟩ := name
    exact ⟨⟨br,x,⟨U,c.cover_kp_l K⟩,D,U,F,c⟩,good⟩

#print axioms gh_actual_empty_root_section
end UltimateL.Intro.RankMarker
