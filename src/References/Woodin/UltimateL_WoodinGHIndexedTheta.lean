import UltimateL_WoodinGHIndexedUnion

/-! Θ(B) is computed inside the seed's relative model. A positive
first-exit union in an indexed counterexample necessarily uses a
presented generator with Θ(B) strictly *above* κ. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.Wadge

variable {w R θ I x f g κ W E B S : M.Domain}

set_option maxHeartbeats 1600000 in
theorem gh_seed_norm_at_iff_internal_theta (seed : Seed (M:=M) B R S)
    (ko : M.IsOrdinal κ) (ne : ∃ z, M.mem z κ)
    {δ : (relativeModel Z S).Domain}
    (th : Theta (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) (seed.real Z) δ) :
    GhSeedNormAt Z R S κ ↔ M.mem κ δ.val := by
  let L := relativeModel Z S
  let V := la_model_zf_l S Z seed.transitive
  let k := ZF.modelsKP V
  let i := la_inner_l Z seed.transitive
  let e : FullMap L M := ⟨Subtype.val,i.inj,i.full⟩
  let r := seed.real Z
  let a : L.Domain := ⟨κ,la_ordinal_l S (ZF.models_kpi_l Z) seed.transitive ko⟩
  have ao : L.IsOrdinal a := (image_ordinal_kp_iff_l e.map e.inj e.full k K).mpr ko
  constructor
  · rintro ⟨G,gn,gf,go⟩
    let u : L.Domain := ⟨G,gn⟩
    have funG := fn0_function_l k ((rq_fn_image_l V Z e.map e.inj e.full r a u).mpr
      (fn0_of_function_l K gf))
    have surjG : L.IsSetSurjectiveOnto (kp_pair_l k) u r a := by
      intro b ba
      obtain ⟨c,cr,cb⟩ := go b.val ba
      obtain ⟨d,dr,rfl⟩ := (e.full r c).mp cr
      exact ⟨d,dr,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 d b u).mpr cb⟩
    have no := partial_code_excludes_theta V th
      (partialRealCode_of_surjection V (fun _ => id) funG surjG)
    have below : L.mem a δ := by
      rcases KP.ordinal_trichotomy_l k ao th.1 with eq|lt|gt
      · exact (no (eq ▸ fun _ => id)).elim
      · exact lt
      · exact (no (ao.transitive.memberSubset gt)).elim
    exact below
  intro below
  have na : ∃ z, L.mem z a := by
    obtain ⟨z,zk⟩ := ne
    obtain ⟨q,qa,_⟩ := (e.full a z).mp zk
    exact ⟨q,qa⟩
  have ex : ∃ G, L.IsSetFunctionFromTo (kp_pair_l k) G r a ∧
      L.IsSetSurjectiveOnto (kp_pair_l k) G r a :=
    Classical.byContradiction fun no => th.2.2 a below ⟨na,no⟩
  obtain ⟨G,gf,go⟩ := ex
  refine ⟨G.val,G.property,image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K)
    e.map e.inj e.full gf,?_⟩
  intro z zk
  obtain ⟨b,ba,rfl⟩ := (e.full a z).mp zk
  obtain ⟨d,dr,db⟩ := go b ba
  exact ⟨d.val,dr,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 d b G).mp db⟩

variable (h : GhIndexedGap Z w R θ I x f g)
    (ko : M.IsOrdinal κ) (early : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ)

include h ko early fail in
theorem gh_indexed_seed_theta_above (br : M.MemberSubset B R) (seed : Seed (M:=M) B R S)
    (od : ∃ y : (relativeModel Z S).Domain, y.val=x ∧ Od_d (M:=relativeModel Z S) y)
    {δ : (relativeModel Z S).Domain}
    (th : Theta (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) (seed.real Z) δ) :
    M.mem κ δ.val := by
  obtain ⟨φ,cl,root⟩ := (gh_seed_point_iff_named_root Z h.real h.dc h.theta
    br seed h.xr h.finite h.minimum).mp od
  obtain ⟨Y,yr,ys,y⟩ := (gh_named_original_root_iff_alternative_graph Z h.real h.dc
    h.theta br seed h.xr h.idx φ cl).mp root
  have yp : ¬ GhPresented Z w R θ Y := fun p => h.miss ⟨φ,cl,Y,y,p⟩
  obtain ⟨V,v⟩ := seed_exists Z Y R
  obtain ⟨G,gN,gf,go⟩ := gh_unpresented_seed_captures_exit Z h.real h.ad h.dc h.theta
    ko early fail yr v yp
  have ne := gh_exit_uncountable Z h.real h.ad h.dc h.theta ko fail
  exact (gh_seed_norm_at_iff_internal_theta Z seed ko ⟨w,ne⟩ th).mp
    ⟨G,gh_real_seed_monotone_param Z seed ys v gN,gf,go⟩

include h ko early fail in
theorem gh_indexed_union_theta_above
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M:=M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M:=M) R W κ E)
    (yes : GhFixedGoal (M:=M) x f g E R) :
    ∃ B S, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ ∃ seed : Seed (M:=M) B R S,
      ∃ δ : (relativeModel Z S).Domain,
      Theta (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z seed.transitive))) (seed.real Z) δ ∧
      M.mem κ δ.val ∧ ∃ y : (relativeModel Z S).Domain, y.val=x ∧ Od_d (M:=relativeModel Z S) y := by
  obtain ⟨B,S,br,bp,seed,root⟩ := gh_jump_named_root Z h.real h.ad h.dc h.theta h.finite h.minimum
    ko early fail parts union h.idx h.xr decode decode_closed yes
  obtain ⟨δ,th⟩ := theta_exists (la_model_zf_l S Z seed.transitive) (seed.real Z)
  have od := (gh_seed_point_iff_named_root Z h.real h.dc h.theta br seed h.xr h.finite h.minimum).mpr
    ⟨decode,decode_closed,root⟩
  exact ⟨B,S,br,bp,seed,δ,th,gh_indexed_seed_theta_above Z h ko early fail br seed od th,od⟩

#print axioms gh_seed_norm_at_iff_internal_theta
#print axioms gh_indexed_seed_theta_above
#print axioms gh_indexed_union_theta_above
end UltimateL.Intro.RankMarker
