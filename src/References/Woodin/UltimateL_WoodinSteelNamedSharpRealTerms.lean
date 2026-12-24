import UltimateL_WoodinSteelNamedSharpTermHull
/-! Actual transitive collapse of the relative EM term model. We enlarge
the base by exactly C and the real carrier, so that the existing quotient
construction (which uses that base as default) applies unchanged. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate NamedBase / namedBase_m (C R B) in M :=
  ⟪∀ y, y ∈ B ↔ y ∈ R ∨ Formula.satisfies_extensionalEq_iff_eq(y,C) ∨ Formula.satisfies_extensionalEq_iff_eq(y,R)⟫

include CM in
private theorem rt_standard {X w : M.Domain} (tr : M.TransitiveSet X) (wx : M.mem w X)
    {nx : Nonempty {x // M.mem x X}} (zX : (rt_model_l X nx).Models ZF) (std : Omega_std_d (M:=M) w) :
    Omega_std_d (M:=rt_model_l X nx) ⟨w,wx⟩ := by
  intro x xw
  obtain ⟨n,hn⟩ := std x.val xw
  let σ : Env (rt_model_l X nx) 1 := ⟨fun _ => x,fun _ => x⟩
  refine ⟨n,(num0_sat_l zX.1 n σ .newest).mp (?_ : Formula.satisfies σ (num0_m n .newest))⟩
  apply (rt_model_delta_l tr nx (num0_delta_l n .newest) σ).mpr
  exact (num0_sat_l Z.1 n _ .newest).mpr hn

set_option maxHeartbeats 3200000 in
theorem named_em_chart_real_terms {w R C S κ μ X c L B h e J D Cw Sw T Dw G Cf P Sf Bf Tf U Ff : M.Domain}
    (real : Baire_d I w R) (std : Omega_std_d (M:=M) w) (cr : M.MemberSubset C R) (s : Seed (M:=M) C R S)
    (inf : M.IsInfiniteCardinal I w μ) (small : M.CardinalLessOrEqual I R μ) (card : M.IsCardinal I κ) (μκ : M.mem μ κ)
    (tr : M.TransitiveSet X) {nx : Nonempty {x // M.mem x X}} (zX : (rt_model_l X nx).Models ZF)
    (wx : M.mem w X) (rx : M.mem R X) (cx : M.mem C X) (sx : M.mem S X)
    (space : Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨w,wx⟩ : (rt_model_l X nx).Domain) ⟨R,rx⟩)
    (seed : Seed (M:=rt_model_l X nx) ⟨C,cx⟩ ⟨R,rx⟩ ⟨S,sx⟩)
    (build : ∀ x : (rt_model_l X nx).Domain, La_d (⟨S,sx⟩ : (rt_model_l X nx).Domain) x)
    (cut : ∀ a, M.mem a κ ↔ M.mem a X ∧ M.IsOrdinal a)
    (src : Smem_d I c X L) (bb : NamedBase (M:=M) C R B)
    (weak : Wsk_d I w c X B Cw Sw T Dw G) (family : Mc_family_d K w κ c X B B Cf P Sf Bf Tf J U Ff)
    (bp : Bp_set_d I w c X B B h J D) (ind : Mc_indiscernible_d I w c X B B h)
    (en : M.IsSetFunctionFromTo I e κ h) (inc : M.IsIncreasingOrdinalSequence I e κ)
    (sub : M.MemberSubset h κ) :
    ∀ {A}, M.MemberSubset A R → La_d S A → ∃ t : Bq_term_m I w B κ T h,
      Wt_eval_d I G bp_seed_l (St_realize_m I t.val) A := by
  let N := rt_model_l X nx
  have ord : M.MemberSubset κ X := fun i hi => ((cut i).mp hi).1
  have cb := (bb C).mpr (.inr (.inl rfl))
  have rB := (bb R).mpr (.inr (.inr rfl))
  have rb : M.MemberSubset R B := fun y hy => (bb y).mpr (.inl hy)
  have bx := tr B weak.point
  have cr' : N.MemberSubset ⟨C,cx⟩ ⟨R,rx⟩ := fun y hy => cr y.val hy
  have std' := rt_standard CM tr wx zX std
  obtainₛ V,seeds := ⟪B ∪ h⟫
  have VX : M.MemberSubset V X := fun y hy => ((seeds y).mp hy).elim (bx y) (fun a => ord y (sub y a))
  obtain ⟨C0,T0,S0,A0,f0,flat⟩ := et_flat_exists_l I Z real.1 c weak.point VX
  obtain ⟨E,q,Q0,v,R0,quo⟩ := et_quotient_exists_l Z (fn0_of_function_l K flat.graph) L
  let ψ : UnarySchema 2 := ⟨closedₛ namedBase_m (.bound 1) (.bound 2) .newest⟩
  let args : Fin 2 → N.Domain := Fin.cases ⟨C,cx⟩ (fun _ => ⟨R,rx⟩)
  let nb : N.Domain := ⟨B,weak.point⟩
  have bb' : NamedBase (M:=N) (args 0) (args 1) nb := fun y => (bb y.val).trans
    ⟨fun h => h.elim Or.inl (fun t => .inr (t.elim (fun eq => .inl (Subtype.ext eq)) (fun eq => .inr (Subtype.ext eq)))),
      fun h => h.elim Or.inl (fun t => .inr (t.elim (fun eq => .inl (congrArg Subtype.val eq)) (fun eq => .inr (congrArg Subtype.val eq))))⟩
  have uniq f (y : N.Domain) : ψ.denote ⟨args,f⟩ y ↔ y=nb := by
    apply (UnarySchema.read_open _ _ _ y).trans
    exact (namedBase_sat_l zX.1 _ (.bound 1) (.bound 2) .newest).trans
      ⟨fun by' => zX.1.eq_of_same_members y nb (fun x => (by' x).trans (bb' x).symm),fun eq => eq.symm ▸ bb'⟩
  have forward (s0 : Bq_term_m I w B κ T h) (x : M.Domain)
      (ev : Wt_eval_d I G bp_seed_l (St_realize_m I s0.val) x) : ∃ t, Rd_entry_d t x f0 :=
    (bq_flat_def_l Z real.1 card.1 src tr ord bx weak flat (fun y hy => (seeds y).mpr (.inl hy))
      (fun y hy => (seeds y).mpr (.inr hy)) ψ args (Fin.cases (Or.inl cb) (fun _ => Or.inl rB)) uniq s0 ev).imp (fun _ h0 => h0.1)
  obtain ⟨H,f,k,iso,kf,_,range,km,nh,zH,elem⟩ := bq_collapse_def_l Z real.1 card.1 src tr ord bx weak family
    bp ind (fun _ hx => hx) sub zX (named_supported_terms_witness Z real.1 src weak zX wx rx cx sx space std' cr'
      seed build cb rb) forward std flat (fun y => seeds y) quo
  have gen (x : M.Domain) (xv : M.mem x V) : ∃ a, Rd_entry_d a x k :=
    (range x).mpr (flat.seed_l Z real.1 src tr xv)
  have all (s' : N.Domain) (sS : s'.val = S) : ∀ x, La_d s' x := (Subtype.ext sS : s'=⟨S,sx⟩).symm ▸ build
  obtain ⟨_,fixed⟩ := named_chart_captures_all Z CM iso.transitive tr zH zX kf km elem real std wx rx space
    (fun r hr => gen r ((seeds r).mpr (.inl (rb r hr)))) (gen C ((seeds C).mpr (.inl cb))) cr s inf small card μκ
    all cut en inc sub (fun a ah => gen a ((seeds a).mpr (.inr ah)))
  intro A ar con
  obtain ⟨t,tx⟩ := (range A).mp ⟨A,fixed ar con⟩
  exact bq_reverse_l Z real.1 src tr weak flat (fun _ hy => (seeds _).mp hy) sub std tx

#print axioms named_em_chart_real_terms
end UltimateL.Intro.RankMarker.SteelCaseTwo
