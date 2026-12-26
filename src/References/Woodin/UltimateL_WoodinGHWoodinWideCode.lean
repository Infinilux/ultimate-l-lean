import UltimateL_WoodinGHWoodinWideBorel
import UltimateL_WoodinGHInfinitaryRead
import UltimateL_WoodinGHInfinitaryFields
import YesMetaZFC.SetTheory.Collapse.RelationRank

/-! Genuine infinitary Boolean codes use finite words over an
arbitrary ordinal alphabet. All basic labels still lie in the
ordinary natural-word universe. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhWideCode / ghWideCode_m (w S c) in M using J :=
  ⟪∃ κ A, KP.ord0_sat_l(κ) ∧ fseq_space_sat_l(w,κ,A) ∧ Bcode_d(w,A,S,c)⟫

set_predicate GhWideCodeRead / ghWideCodeRead_m (w S c x) in M using J :=
  ⟪∃ κ A, KP.ord0_sat_l(κ) ∧ fseq_space_sat_l(w,κ,A) ∧ Bsat_d(w,A,S,c,x)⟫

private theorem gh_fn_target_sub {F a X Y : M.Domain}
    (f : M.IsSetFunctionFromTo J F a X)
    (maps : ∀ b v, M.PairMember J b v F → M.mem v Y) :
    M.IsSetFunctionFromTo J F a Y := by
  refine ⟨f.1,f.2.1,fun b ba => ?_⟩
  obtain ⟨v,_,bv⟩ := f.2.2 b ba
  exact ⟨v,maps b v bv,bv⟩

include Z in
theorem gh_wide_btree_alphabet_lift {w κ ν A D S T E L B : M.Domain}
    (a : Fseq_space_d J w κ A) (d : Fseq_space_d J w ν D)
    (sub : M.MemberSubset κ ν) (c : Btree_d J w A S T E L B) :
    Btree_d J w D S T E L B := by
  refine ⟨⟨?_,?_⟩,c.edges,c.wf,c.root,c.neg_sub,c.leaf_fn,c.leaf,c.neg⟩
  · intro t tt
    obtain ⟨n,nw,tf⟩ := (a t).mp (c.tree.1 t tt)
    exact (d t).mpr ⟨n,nw,gh_fn_target_sub Z tf (fun b v bv => sub v (tf.output_mem_of_pairMember bv))⟩
  · intro t tt u ud ut
    obtain ⟨n,nw,tf⟩ := (a t).mp (c.tree.1 t tt)
    obtain ⟨m,mw,uf⟩ := (d u).mp ud
    have uf' := gh_fn_target_sub Z uf (fun b v ⟨p,pr,pu⟩ => tf.output_mem_of_pairMember ⟨p,pr,ut p pu⟩)
    exact c.tree.2 t tt u ((a u).mpr ⟨m,mw,uf'⟩) ut

theorem gh_wide_code_alphabet_lift {w κ ν A D S c : M.Domain}
    (a : Fseq_space_d J w κ A) (d : Fseq_space_d J w ν D)
    (sub : M.MemberSubset κ ν) (code : Bcode_d J w A S c) : Bcode_d J w D S c := by
  obtain ⟨T,E,L,B,p,tree⟩ := code
  exact ⟨T,E,L,B,p,gh_wide_btree_alphabet_lift Z a d sub tree⟩

/-- Once the code is valid, its truth does not depend on the
ambient sequence space used to type the exact same code. -/
theorem gh_wide_code_read_iff {w S A c x : M.Domain} (code : Bcode_d J w A S c)
    (valid : GhWideCode Z w S c) :
    GhWideCodeRead Z w S c x ↔ Bsat_d J w A S c x := by
  obtain ⟨κ,A',ok,fs,bc⟩ := valid
  obtain ⟨T,E,L,B,p,tree⟩ := code
  obtain ⟨V,ev,_⟩ := bsem_exists_unique_l J Z tree.wf L B x
  obtain ⟨e,empty,_⟩ := tree.root
  have read := bsat_root_l J Z p tree ev empty
  refine ⟨?_,?_⟩
  · rintro ⟨ν,D,o,ds,T',E',L',B',p',g,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := bpack_unique_l J p p'
    exact read.mpr ((bsat_root_l J Z p g ev empty).mp ⟨T,E,L,B,p,g,h⟩)
  · intro yes
    obtain ⟨U,H,N,F,p',g⟩ := bc
    obtain ⟨rfl,rfl,rfl,rfl⟩ := bpack_unique_l J p p'
    exact ⟨κ,A',ok,fs,(bsat_root_l J Z p g ev empty).mpr (read.mp yes)⟩

#print axioms gh_wide_btree_alphabet_lift
#print axioms gh_wide_code_read_iff


set_predicate GhWideFamilyBound / ghWideFamilyBound_m (w S H i κ) in M using J :=
  ⟪KP.ord0_sat_l(κ) ∧ ∃ c A, rd_entry0_sat_l(i,c,H) ∧
    fseq_space_sat_l(w,κ,A) ∧ Bcode_d(w,A,S,c)⟫

/-- A single actual ordinal alphabet holds every code in the family,
and also its original ordinal indices. No boundedness hypothesis on
the given sequence of code sizes is required. -/
theorem gh_wide_family_alphabet {w S H : M.Domain}
    (hw : M.IsOmega w) (hf : M.IsSetFunction J H)
    (family : ∀ i c, Rd_entry_d i c H → M.IsOrdinal i ∧ GhWideCode Z w S c) :
    ∃ κ A, M.IsOrdinal κ ∧ Fseq_space_d J w κ A ∧ GhWideBfam J w κ A S H := by
  obtain ⟨D,dom⟩ := entry_domain_l M Z H
  let φ : BinarySchema 3 := ⟨closedₛ ghWideFamilyBound_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [w,S,H].get i,fun _ => w⟩
  have sat i r : φ.denote ρ i r ↔ GhWideFamilyBound Z w S H i r := by
    simp only [φ,schema_eval,ghWideFamilyBound_sat_l Z K Z.1]
    rfl
  obtain ⟨C,cc⟩ := ZF.collection_exists_d Z φ ρ D (by
    intro i id
    obtain ⟨c,ic⟩ := (dom i).mp id
    obtain ⟨r,A,ord,fs,h⟩ := (family i c ic).2
    exact ⟨r,(sat i r).mpr ⟨ord,c,A,ic,fs,h⟩⟩)
  obtainₛ U,un := ⟪C ∪ D⟫
  obtainₛ O,o := ⟪r ∈ U | KP.ord0_sat_l(r)⟫
  obtain ⟨κ,ord,sub⟩ := gh_field_bound Z (A:=O) (fun r ro => ((o r).mp ro).2)
  obtain ⟨A,fs⟩ := ZF.fseq_space_exists_l J Z hw κ
  refine ⟨κ,A,ord,fs,hf,fun i c ic => ⟨?_,?_⟩⟩
  · exact sub i ((o i).mpr ⟨(un i).mpr (.inr ((dom i).mpr ⟨c,ic⟩)),(family i c ic).1⟩)
  · obtain ⟨r,rc,hr⟩ := cc i ((dom i).mpr ⟨c,ic⟩)
    obtain ⟨ro,c',B,ic',bs,code⟩ := (sat i r).mp hr
    obtain rfl := hf.2 i c c' ic ic'
    have rk := sub r ((o r).mpr ⟨(un r).mpr (.inl rc),ro⟩)
    exact gh_wide_code_alphabet_lift Z bs fs (ord.transitive.memberSubset rk) code

/-- The actual join code and its all-real readout. This is a native
wellordered union, with complement obtained by putting a negation
at the new root of a singleton family. -/
theorem gh_wide_native_join {w S H z E : M.Domain}
    (hw : M.IsOmega w) (empty : ∀ a, ¬ M.mem a z) (zw : M.mem z w)
    (hf : M.IsSetFunction J H)
    (family : ∀ i c, Rd_entry_d i c H → M.IsOrdinal i ∧ GhWideCode Z w S c)
    (hE : M.mem z E → ∃ i c, Rd_entry_d i c H ∧ ∀ j d, Rd_entry_d j d H → j = i) :
    ∃ c, Bjoin_d J w z H E c ∧ GhWideCode Z w S c ∧ ∀ x,
      GhWideCodeRead Z w S c x ↔
        (M.mem z E ∧ ¬ ∃ i d, Rd_entry_d i d H ∧ GhWideCodeRead Z w S d x) ∨
        (¬ M.mem z E ∧ ∃ i d, Rd_entry_d i d H ∧ GhWideCodeRead Z w S d x) := by
  obtain ⟨κ,A,ord,fs,fam⟩ := gh_wide_family_alphabet Z hw hf family
  obtain ⟨c,join,code,read⟩ := gh_wide_bjoin_exists_l J Z hw fs empty zw fam hE
  have vc : GhWideCode Z w S c := ⟨κ,A,ord,fs,code⟩
  refine ⟨c,join,vc,fun x => (gh_wide_code_read_iff Z code vc).trans ((read x).trans ?_)⟩
  have eq : (∃ i d, Rd_entry_d i d H ∧ Bsat_d J w A S d x) ↔
      ∃ i d, Rd_entry_d i d H ∧ GhWideCodeRead Z w S d x := by
    constructor
    · rintro ⟨i,d,id,hit⟩
      exact ⟨i,d,id,⟨κ,A,ord,fs,hit⟩⟩
    · rintro ⟨i,d,id,hit⟩
      exact ⟨i,d,id,(gh_wide_code_read_iff Z (fam.2 i d id).2 (family i d id).2).mp hit⟩
  exact or_congr (and_congr Iff.rfl (not_congr eq)) (and_congr Iff.rfl eq)

theorem gh_wide_native_union {w S H : M.Domain}
    (hw : M.IsOmega w) (hf : M.IsSetFunction J H)
    (family : ∀ i c, Rd_entry_d i c H → M.IsOrdinal i ∧ GhWideCode Z w S c) :
    ∃ c, GhWideCode Z w S c ∧ ∀ x,
      GhWideCodeRead Z w S c x ↔ ∃ i d, Rd_entry_d i d H ∧ GhWideCodeRead Z w S d x := by
  obtain ⟨z,empty,zw⟩ := hw.1.1
  obtain ⟨c,_,vc,read⟩ := gh_wide_native_join Z hw empty zw hf family (E:=z) (fun h => (empty z h).elim)
  exact ⟨c,vc,fun x => by simpa only [empty z,false_and,not_false_eq_true,true_and,false_or] using read x⟩

#print axioms gh_wide_family_alphabet
#print axioms gh_wide_native_join
#print axioms gh_wide_native_union
end UltimateL.Intro.RankMarker
