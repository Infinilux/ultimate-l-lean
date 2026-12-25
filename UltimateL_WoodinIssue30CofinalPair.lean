import UltimateL_WoodinIssue30TreeSum

/-!
# Issue 30: collect the varying local alphabets inside the model

For every κ ∈ λ, one local pair may be used for posets of size ≤ κ.
Nothing supplies a set of supports or a choice sequence. The formula
to which ZF Collection is applied retains the two trees, GroundPair
(including the same original A), and the entire forcing test. It is
not a predicate about a list of external generics.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

attribute [local simp] cr_force_cover_fields_m_freeClosed in
set_predicate Issue30Support / issue30Support_m (w R A k H) in M using Z, Z.1, I :=
  ⟪∃ Y F T S, groundPair_sat_l(w,R,A,H,Y,F,T,S) ∧
    ∀ P U, Formula.satisfies_cardinalLessOrEqual_iff(P,k) → cond_order_sat_l(P,U,P) →
      cr_force_cover_sat_l(P,U,w,Y,F,T,S)⟫

/-- Collect alphabets only. Witness trees can be recovered by existential
elimination whenever needed, with their full internal forcing property. -/
theorem issue30_collect_support {δ w R A : M.Domain}
    (localAt : ∀ k, M.mem k δ → ∃ H, Issue30Support C w R A k H) :
    ∃ B, ∀ k, M.mem k δ → ∃ H, M.MemberSubset H B ∧ Issue30Support C w R A k H := by
  let φ : BinarySchema 3 :=
    ⟨closedₛ issue30Support_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [w,R,A].get i,fun _ => w⟩
  have sat k H : φ.denote ρ k H ↔ Issue30Support C w R A k H := by
    simp only [φ,schema_read,issue30Support_sat_l C]
    rfl
  have total k (hk : M.mem k δ) : ∃ H, φ.denote ρ k H := by
    obtain ⟨H,hit⟩ := localAt k hk
    exact ⟨H,(sat k H).mpr hit⟩
  obtain ⟨D,collect⟩ := ZF.collection_exists_d Z φ ρ δ total
  obtainₛ B,un := ⟪⋃D⟫
  refine ⟨B,?_⟩
  intro k hk
  obtain ⟨H,hd,hit⟩ := collect k hk
  exact ⟨H,fun t ht => (un t).mpr ⟨H,hd,ht⟩,(sat k H).mp hit⟩

set_predicate Issue30Degrees / issue30Degrees_m (a:8) bound in M
    using C, Z, Z.1, I, (ZF.modelsKP Z) satisfies issue30Degrees_sat_l :=
  ⟪KP.ord0_sat_l(a[0]) ∧ a[1] ∈ a[0] ∧
    ∀ k ∈ a[0] , ∃ H, Issue30Support(a[1] ,a[2] ,a[3] ,k,H)⟫

private theorem issue30_countable_degrees
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (a : Fin 8 → M.Domain) (input : Issue30Degrees C a) : Steel_uniform_pair_d C a := by
  let δ := a 0
  let w := a 1
  let R := a 2
  let A := a 3
  obtain ⟨ord,wd,localAt⟩ := input
  obtain ⟨B,all⟩ := issue30_collect_support C localAt
  obtain ⟨_,_,_,_,_,_,init,_⟩ := all w wd
  have hw : M.IsOmega w := init.1.1
  obtain ⟨Q,letters⟩ := ZF.exists_cartesianProduct Z I w B
  obtain ⟨K,words⟩ := ZF.fseq_space_exists_l I Z hw Q
  have uniform k (hk : M.mem k δ) :
      ∃ V W, GroundPair Z w R A B Q K V W ∧
        ∀ P U, M.CardinalLessOrEqual I P k → Cond_order_d M P U P →
          Cr_force_cover_d (M:=M) P U w Q K V W := by
    obtain ⟨H,sub,Y,F,T,S,pair,covers⟩ := all k hk
    obtain ⟨real,yl,yw,t,s,ground⟩ := pair
    obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I sub
    obtain ⟨_,lift⟩ := exists_coord_inj Z yl letters inc
    obtain ⟨V,tV,nV,pV⟩ := recode_tree_of_inj Z hw lift yw words t
    obtain ⟨W,tW,nW,pW⟩ := recode_tree_of_inj Z hw lift yw words s
    refine ⟨V,W,⟨real,letters,words,tV,tW,?_⟩,?_⟩
    · exact fun x fx => ⟨(pV x).trans (ground x fx).1,(pW x).trans (ground x fx).2⟩
    · intro P U small O
      refine issue30_force_cover_mono_countable C count O (covers P U small O) ?_
      intro N ZN e J
      exact ⟨fun x => (recode_projection_image Z ZN e hw lift yw words t nV x).mpr,
        fun x => (recode_projection_image Z ZN e hw lift yw words s nW x).mpr⟩
  obtain ⟨_,_,seed,_⟩ := uniform w wd
  apply issue30_small_complement C seed
  intro P U small O
  obtain ⟨k,hk,le⟩ := ZF.ordinal_small_bound_l I Z ord small
  obtain ⟨V,W,pair,covers⟩ := uniform k hk
  exact ⟨V,W,pair,covers P U le O⟩

/-- A single pair for all forcing sizes below δ. The two trees,
alphabet, product and word space in the hypothesis can all depend
on the local bound. No external countability or well-foundedness,
no regularity of δ, and no common tree support are assumed. -/
theorem issue30_cofinal_small_complement {δ w R A : M.Domain}
    (ord : M.IsOrdinal δ) (wd : M.mem w δ)
    (localAt : ∀ k, M.mem k δ → ∃ H Y F T S,
      GroundPair Z w R A H Y F T S ∧
      ∀ P U, M.CardinalLessOrEqual I P k → Cond_order_d M P U P →
        Cr_force_cover_d (M:=M) P U w Y F T S) :
    ∃ Ω Q K V W, M.IsOrdinal Ω ∧ GroundPair Z w R A Ω Q K V W ∧
      ∀ P U, M.CardinalLess I P δ → Cond_order_d M P U P →
        QComplements (M:=M) P U w Q K V W := by
  let ρ : Env M 8 := ⟨fun i => [δ,w,R,A,w,w,w,w].get i,fun _ => w⟩
  obtain ⟨N,_,th,η,transfer,f,onto⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  let CN := (th ZFC).mpr C
  have prem := (issue30Degrees_sat_l C ρ).mpr ⟨ord,wd,localAt⟩
  have np := (issue30Degrees_sat_l CN η).mp
    ((transfer _ issue30Degrees_m_freeClosed).mp prem)
  have out := issue30_countable_degrees CN ⟨f,onto⟩ η.bound np
  exact (steel_uniform_pair_sat_l C (ZF.modelsKP Z) ρ).mp ((transfer _ steel_uniform_pair_m_freeClosed).mpr
    ((steel_uniform_pair_sat_l CN (ZF.modelsKP (ZFC.models_zf_l CN)) η).mpr out))

#print axioms issue30_collect_support
#print axioms issue30_cofinal_small_complement
end UltimateL.Intro.WeakCollapse
