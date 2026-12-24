import UltimateL_WoodinGHLocalNameStorage
import YesMetaZFC.SetTheory.Definitional.Project.PureLift
import YesMetaZFC.SetTheory.Collapse.Transport

/-! Only the positive and negative witness queries of two fixed source
formulas, plus membership separation, are needed for the local hull.
Atoms are expanded before taking subformulas: in a nontransitive hull,
"subset" and "same members" would otherwise introduce hidden quantifiers. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

noncomputable def ghPureQueries {n} (φ : Formula 1 n) (cl : φ.FreeClosed) : Lr_family :=
  lr_queries_l (pure_raise_m (source_core_l φ)) (pure_raise_closed_l _ (source_core_closed_l φ cl))

noncomputable def ghDiffQuery : UnarySchema 2 :=
  ⟨closedₛ .neg (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))⟩

noncomputable def ghFixedHullQueries : Lr_family :=
  ⟨2,ghDiffQuery⟩ ::
    (ghPureQueries (ghReady_m (.newest : Term 1)) (ghReady_m_freeClosed (.newest : Term 1) rfl) ++
    ghPureQueries (gh_raw_od_m decode) (gh_raw_od_closed decode decode_closed))

variable {H C : M.Domain}
variable (hc : M.MemberSubset H C)
variable (hn : Nonempty {y // M.mem y H}) (cn : Nonempty {y // M.mem y C})
local_alias "L" => rt_model_l H hn
local_alias "N" => rt_model_l C cn

noncomputable def ghHullInc : L.Domain → N.Domain := fun x => ⟨x.val,hc x.val x.property⟩

/-- A finite query family; each witness is read in the actual upper set C.
Neither an ambient truth predicate nor all-formula elementarity is a field. -/
def GhHullQueries (Q : Lr_family) : Prop :=
  ∀ q ∈ Q, ∀ ρ : Env L q.1,
    (∃ y : N.Domain, q.2.denote (image_env_l (ghHullInc hc hn cn) ρ) y) →
    ∃ a : L.Domain, q.2.denote (image_env_l (ghHullInc hc hn cn) ρ) (ghHullInc hc hn cn a)

set_option maxHeartbeats 1700000 in
private theorem localFragmentCore {n} (φ : Formula 0 n) (cl : φ.FreeClosed)
    (witness : GhHullQueries hc hn cn (lr_queries_l (pure_raise_m φ) (pure_raise_closed_l φ cl)))
    (ρ : Env L n) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔
      Definitional.Semantics.satisfies Semantics.interpretation (image_env_l (ghHullInc hc hn cn) ρ) φ := by
  let inc := ghHullInc hc hn cn
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at cl <;>
    simp only [Definitional.Semantics.satisfies]
  case mem s t =>
    simp only [eval_image_env_l]
    rfl
  case atom r h ts => exact (Nat.not_lt_zero _ h).elim
  case neg φ ih => exact not_congr (ih cl witness ρ)
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    have left := ih cl.1 (fun q hq => witness q (List.mem_append_left _ hq)) ρ
    have right := jh cl.2 (fun q hq => witness q (List.mem_append_right _ hq)) ρ
    first | exact and_congr left right | exact or_congr left right |
      exact imp_congr left right | exact iff_congr left right
  case existsE φ ih =>
    let q : UnarySchema _ := ⟨closedₛ[pure_raise_closed_l φ cl] (pure_raise_m φ)⟩
    have save := witness ⟨_,q⟩ (List.mem_cons_self ..) ρ
    have keep : GhHullQueries hc hn cn (lr_queries_l (pure_raise_m φ) (pure_raise_closed_l φ cl)) :=
      fun q hq => witness q (List.mem_cons_of_mem _ hq)
    have at' (a : L.Domain) := ih cl keep (ρ.push a)
    simp only [image_env_push_l] at at'
    have read (y : N.Domain) : q.denote (image_env_l inc ρ) y ↔
        Definitional.Semantics.satisfies Semantics.interpretation ((image_env_l inc ρ).push y) φ :=
      (UnarySchema.read_open _ (pure_raise_closed_l φ cl) _ y).trans (pure_raise_sat_l φ _)
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨inc a,(at' a).mp ha⟩
    · rintro ⟨y,hy⟩
      obtain ⟨a,ha⟩ := save ⟨y,(read y).mpr hy⟩
      exact ⟨a,(at' a).mpr ((read (inc a)).mp ha)⟩
  case forallE φ ih =>
    let q : UnarySchema _ := ⟨closedₛ[pure_raise_closed_l φ cl] (pure_raise_m φ)⟩
    have save := witness ⟨_,q.neg⟩ (List.mem_cons_self ..) ρ
    have keep : GhHullQueries hc hn cn (lr_queries_l (pure_raise_m φ) (pure_raise_closed_l φ cl)) :=
      fun q hq => witness q (List.mem_cons_of_mem _ hq)
    have at' (a : L.Domain) := ih cl keep (ρ.push a)
    simp only [image_env_push_l] at at'
    have read (y : N.Domain) : q.neg.denote (image_env_l inc ρ) y ↔
        ¬ Definitional.Semantics.satisfies Semantics.interpretation ((image_env_l inc ρ).push y) φ :=
      (UnarySchema.denote_neg q _ y).trans (not_congr
        ((UnarySchema.read_open _ (pure_raise_closed_l φ cl) _ y).trans (pure_raise_sat_l φ _)))
    constructor
    · intro all y
      apply Classical.byContradiction
      intro hy
      obtain ⟨a,ha⟩ := save ⟨y,(read y).mpr hy⟩
      exact (read (inc a)).mp ha ((at' a).mp (all a))
    · intro h a
      exact (at' a).mpr (h (inc a))

theorem gh_local_fragment_agreement {n} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (witness : GhHullQueries hc hn cn (ghPureQueries φ cl)) (ρ : Env L n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (ghHullInc hc hn cn) ρ) φ :=
  (source_core_sat_l φ ρ).symm.trans ((localFragmentCore hc hn cn (source_core_l φ)
    (source_core_closed_l φ cl) witness ρ).trans (source_core_sat_l φ _))

include Z in
theorem gh_local_fragment_extensional (tc : M.TransitiveSet C)
    (witness : GhHullQueries hc hn cn [⟨2,ghDiffQuery⟩]) : Mc_ext_d H := by
  intro a ah b bh same
  let u : L.Domain := ⟨a,ah⟩
  let v : L.Domain := ⟨b,bh⟩
  let ρ : Env L 2 := ⟨fun i => [u,v].get i,fun _ => u⟩
  have read (z : N.Domain) : ghDiffQuery.denote (image_env_l (ghHullInc hc hn cn) ρ) z ↔
      ¬ (M.mem z.val a ↔ M.mem z.val b) := by
    simp only [ghDiffQuery,schema_read,Formula.satisfies_neg_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff]
    rfl
  apply Z.1.eq_of_same_members a b
  intro z
  by_cases zc : M.mem z C
  · apply Classical.byContradiction
    intro h
    obtain ⟨e,he⟩ := witness ⟨2,ghDiffQuery⟩ (List.mem_singleton_self ..) ρ
      ⟨⟨z,zc⟩,(read ⟨z,zc⟩).mpr h⟩
    exact (read (ghHullInc hc hn cn e)).mp he (same e.val e.property)
  · exact iff_of_false (fun h => zc (tc a (hc a ah) z h)) (fun h => zc (tc b (hc b bh) z h))

variable {S w R f g β X A F x : M.Domain}

include Z in
set_option maxHeartbeats 2100000 in
/-- A local real-named hull need close only the explicit finite fragment
above. Its ambient Mostowski collapse is genuinely Ready, has the same
seed and all the literal reals, and passes the original fixed test. -/
theorem gh_local_fixed_of_query_hull (real : Baire_d J w R) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (lim : M.IsLimitOrdinal β) (up : Ja_d S β X) (sX : M.mem S X)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (hX : M.mem H X) (fX : M.mem F X)
    (sub : M.MemberSubset H C) (sH : M.mem S H) (all : M.MemberSubset S H)
    (fn : M.IsSetFunctionFromTo J F R H) (onto : M.IsSetSurjectiveOnto J F R H)
    (tc : M.TransitiveSet C) (sc : M.mem S C) (ready : GhReadyAt (M := M) S C sc)
    (root : GhNativeRootDecoder (M := M) C x decode)
    (close : GhHullQueries sub ⟨⟨S,sH⟩⟩ ⟨⟨S,sc⟩⟩ ghFixedHullQueries) :
    ∃ E, M.mem E X ∧ M.MemberSubset E R ∧ GhFixedGoal (M := M) x f g E R := by
  let hn : Nonempty {y // M.mem y H} := ⟨⟨S,sH⟩⟩
  let cn : Nonempty {y // M.mem y C} := ⟨⟨S,sc⟩⟩
  have ext := gh_local_fragment_extensional Z sub hn cn tc (fun q hq => by
    obtain rfl := List.mem_singleton.mp hq
    exact close _ (List.mem_cons_self ..))
  obtain ⟨T,L,tt,iso,read⟩ := mc_collapse_l (ZF.models_kpi_l Z) ext
  have copy := iso.bijection_l K
  have fixed y (ys : M.mem y S) : Rd_entry_d y y L := by
    obtain ⟨z,_,yz⟩ := copy.1.1.2.2 y (all y ys)
    have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) seed.transitive all ys ((read y z).mp yz).2
    exact eq.symm ▸ yz
  obtain ⟨t,ht,st⟩ := copy.1.1.2.2 S sH
  have eq := mc_fixed_subset_l (ZF.models_kpi_l Z) seed.transitive all
    (show M.MemberSubset S S from fun _ => id) ((read S t).mp st).2
  subst t
  let tn : Nonempty {y // M.mem y T} := ⟨⟨S,ht⟩⟩
  have rrS : M.mem R S := by
    obtain ⟨p,pa,tr,ps,_⟩ := seed
    exact tr p ps R ((pa R).mpr (.inr rfl))
  have rs := seed.transitive R rrS
  have xs := rs x xr
  have xh := all x xs
  have xt := (iso.function.bound_l (fixed x xs)).2
  let ρs : Env (rt_model_l H hn) 1 := ⟨fun _ => ⟨S,sH⟩,fun _ => ⟨S,sH⟩⟩
  let ηs : Env (rt_model_l T tn) 1 := ⟨fun _ => ⟨S,ht⟩,fun _ => ⟨S,ht⟩⟩
  let ρx : Env (rt_model_l H hn) 1 := ⟨fun _ => ⟨x,xh⟩,fun _ => ⟨x,xh⟩⟩
  let ηx : Env (rt_model_l T tn) 1 := ⟨fun _ => ⟨x,xt⟩,fun _ => ⟨x,xt⟩⟩
  let φ := ghReady_m (.newest : Term 1)
  let ψ := gh_raw_od_m decode
  have clφ : φ.FreeClosed := ghReady_m_freeClosed _ rfl
  have clψ : ψ.FreeClosed := gh_raw_od_closed decode decode_closed
  have ccφ : GhHullQueries sub hn cn (ghPureQueries φ clφ) :=
    fun q hq => close q (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
  have ccψ : GhHullQueries sub hn cn (ghPureQueries ψ clψ) :=
    fun q hq => close q (List.mem_cons_of_mem _ (List.mem_append_right _ hq))
  have sC : Formula.satisfies (image_env_l (ghHullInc sub hn cn) ρs) φ :=
    (ghReady_sat_l (rt_model_ext_l Z.1 tc cn) _ .newest).mpr ready
  have xC : Formula.satisfies (image_env_l (ghHullInc sub hn cn) ρx) ψ := root.2
  have sT := (iso.toMc_map_d.formula_l hn tn φ clφ ρs ηs (fun _ => st)).mp
    ((gh_local_fragment_agreement sub hn cn φ clφ ccφ ρs).mpr sC)
  have xT := (iso.toMc_map_d.formula_l hn tn ψ clψ ρx ηx (fun _ => fixed x xs)).mp
    ((gh_local_fragment_agreement sub hn cn ψ clψ ccψ ρx).mpr xC)
  exact gh_local_fixed_test_of_named_collapse Z real dc idx xr lim up ar seed sX hX fX
    (fun y yr => all y (rs y yr)) fn onto tt iso (fun y yr => fixed y (rs y yr)) ht
    ((ghReady_sat_l (rt_model_ext_l Z.1 tt tn) ηs .newest).mp sT) ⟨xt,xT⟩

#print axioms gh_local_fragment_agreement
#print axioms gh_local_fragment_extensional
#print axioms gh_local_fixed_of_query_hull
end UltimateL.Intro.RankMarker
