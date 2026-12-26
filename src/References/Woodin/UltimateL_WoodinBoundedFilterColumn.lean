import UltimateL_WoodinBoundedFilterQueries
import UltimateL_WoodinHomStarComplement

/-! # One uniform filter column and two independently numbered lookups

A fixed recipe needs one ordinal code for *all* parameters in Γ, not a
fresh code per row. Each model reserves room for its own index in one
actual bounded answer table; two models need not use the same index. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v t
section Construction
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Contain the actual set of *all* paired inputs in one rank, and
take one OD index of the single graph of the recipe over that rank. -/
theorem bounded_filter_one_code_for_pointclass (φ : UnarySchema 2) (R Γ : M.Domain) :
    ∃ q, M.IsOrdinal q ∧ ∀ b, M.mem b Γ → BoundedFilterCode Z φ R Γ b q := by
  obtain ⟨S,sing⟩ := KP.exists_pair (ZF.modelsKP Z) Γ Γ
  obtain ⟨C,cart⟩ := ZF.exists_cartesianProduct Z I S Γ
  obtain ⟨A,pair⟩ := KP.exists_pair (ZF.modelsKP Z) R C
  obtain ⟨θ,V,rank,av⟩ := ZF.v_cover_l I Z A
  have rv := v_transitive_l I rank A av R ((pair R).mpr (.inl rfl))
  have cv := v_transitive_l I rank A av C ((pair C).mpr (.inr rfl))
  obtain ⟨q,F,oq,eval,fn,graph⟩ := exists_bounded_filter_code Z φ ⟨Fin.elim0,fun _ => R⟩ rank
  refine ⟨q,oq,?_⟩
  intro b bg
  obtain ⟨p,pair⟩ := I.total Γ b
  have pc : M.mem p C := (cart p).mpr ⟨Γ,(sing Γ).mpr (.inl rfl),b,bg,pair⟩
  exact ⟨θ,V,p,F,rank,rv,v_transitive_l I rank C cv p pc,pair,eval,fn,graph⟩

/-- Actual structure of a bounded query table, with the fixed filter
column certified rowwise by its one ordinal code. -/
structure BoundedFilterColumn (φ : UnarySchema 2) (R Γ β Q D F q : M.Domain) : Prop where
  ordinal : M.IsOrdinal β
  column : M.mem q β
  index : M.IsCartesianProduct I Q Γ β
  target : M.IsPowerSetOf D R
  function : M.IsSetFunctionFromTo I F Q D
  onto : M.IsSetSurjectiveOnto I F Q D
  read : ∀ b r t A, M.mem b Γ → M.mem r β → KPair_d M t b r →
    (Rd_entry_d t A F ↔ Output Z R Γ b r A)
  code : ∀ b, M.mem b Γ → BoundedFilterCode Z φ R Γ b q

/-- Expand the old all-output bound once before collecting the graph.
The new designated column is populated for every original parameter b. -/
theorem bounded_catalog_with_filter_column (φ : UnarySchema 2) {R Γ : M.Domain}
    (each : ∀ A, M.MemberSubset A R → ∃ q, OutputIndex Z R Γ A q) :
    ∃ β Q D F q, BoundedFilterColumn Z φ R Γ β Q D F q := by
  obtain ⟨β₀,oβ₀,old⟩ := bounded_output_indices Z each
  obtain ⟨q,oq,codes⟩ := bounded_filter_one_code_for_pointclass Z φ R Γ
  obtain ⟨T,pair⟩ := KP.exists_pair (ZF.modelsKP Z) β₀ q
  obtain ⟨β,V,rank,tv⟩ := ZF.v_cover_l I Z T
  have oldLess := ZF.v_ordinal_height_l Z rank oβ₀
    (v_transitive_l I rank T tv β₀ ((pair β₀).mpr (.inl rfl)))
  have qβ := ZF.v_ordinal_height_l Z rank oq (v_transitive_l I rank T tv q ((pair q).mpr (.inr rfl)))
  have ord := v_ordinal_l I rank
  obtain ⟨Q,D,F,prod,pow,fn,read⟩ := bounded_output_graph Z (R:=R) (Γ:=Γ) (β:=β)
  refine ⟨β,Q,D,F,q,ord,qβ,prod,pow,fn,?_,read,codes⟩
  intro A ad
  obtain ⟨r,rβ₀,_,b,bg,out⟩ := old A ((pow A).mp ad)
  have rβ := ord.transitive β₀ oldLess r rβ₀
  obtain ⟨t,tp⟩ := I.total b r
  exact ⟨t,(prod t).mpr ⟨b,bg,r,rβ,tp⟩,(read b r t A bg rβ tp).mpr out⟩

/-- This bounded catalog is an object of the *one actual* relative
model, including its internal powerset, not of the surrounding model. -/
theorem relative_catalog_with_filter_column (φ : UnarySchema 2) {w R Γ S : M.Domain}
    (real : Baire_d I w R) (top : TopGamma (M:=M) w R Γ) (seed : Seed (M:=M) Γ R S) :
    let L := relativeModel Z S
    let W := la_model_zf_l S Z seed.transitive
    ∃ β Q D F q : L.Domain, BoundedFilterColumn W φ (seed.real Z) (gamma Z seed) β Q D F q := by
  let W := la_model_zf_l S Z seed.transitive
  apply bounded_catalog_with_filter_column W φ
  intro A sub
  obtain ⟨b,bg,q,oq,c⟩ := internal_single Z real top seed A
  exact ⟨q,oq,b,bg,output_of_code W c sub⟩

include Z in
/-- Extract the one actual row addressed by b and the model's own q. -/
theorem BoundedFilterColumn.lookup {φ : UnarySchema 2} {R Γ β Q D F q b : M.Domain}
    (col : BoundedFilterColumn Z φ R Γ β Q D F q) (bg : M.mem b Γ) :
    ∃ t A, KPair_d M t b q ∧ M.mem t Q ∧ Rd_entry_d t A F ∧ Output Z R Γ b q A := by
  obtain ⟨t,tp⟩ := I.total b q
  obtain ⟨A,out⟩ := output_exists Z R Γ b q
  exact ⟨t,A,tp,(col.index t).mpr ⟨b,bg,q,col.column,tp⟩,
    (col.read b q t A bg col.column tp).mpr out,out⟩

include Z in
theorem BoundedFilterColumn.row_value {φ : UnarySchema 2} {R Γ β Q D F q b t A : M.Domain}
    (col : BoundedFilterColumn Z φ R Γ β Q D F q) (bg : M.mem b Γ) (tp : KPair_d M t b q)
    (hit : Rd_entry_d t A F) (cover : ∀ x, M.mem x R ↔ ∃ C, M.mem C Γ ∧ M.mem x C) (x : M.Domain) :
    M.mem x A ↔ M.mem x R ∧ φ.denote (boundedFilterEnv Γ b R) x := by
  have output := (col.read b q t A bg col.column tp).mp hit
  exact (output x).trans (and_congr_right fun _ =>
    (query_of_bounded_filter_code Z φ cover (col.code b bg) x).trans (and_iff_right ‹M.mem x R›))

end Construction

section PairLookup
variable {M : Structure.{u}} {N : Structure.{v}} {T : Structure.{t}}
variable (Z : M.Models ZF) (W : N.Models ZF) (ZT : T.Models ZF)
variable (e : FullMap M T) (f : FullMap N T)

include ZT in
/-- Read two independent catalog addresses for the same filter and
parameter. Equality of the actual answer follows from the bounded
formula alone; equality of ordinal codes or of catalog bounds is not
asserted or used anywhere. -/
theorem paired_bounded_filter_catalog_lookup (φ : Delta0UnarySchema 2)
    {R Γ β Q D F q b : M.Domain} {R' Γ' β' Q' D' F' q' b' : N.Domain}
    (u : BoundedFilterColumn Z φ.toUnarySchema R Γ β Q D F q)
    (v : BoundedFilterColumn W φ.toUnarySchema R' Γ' β' Q' D' F' q')
    (re : e.map R = f.map R') (ge : e.map Γ = f.map Γ') (be : e.map b = f.map b')
    (bg : M.mem b Γ) (bg' : N.mem b' Γ')
    (c : ∀ x, M.mem x R ↔ ∃ C, M.mem C Γ ∧ M.mem x C)
    (c' : ∀ y, N.mem y R' ↔ ∃ C, N.mem C Γ' ∧ N.mem y C) :
    ∃ t A t' A', KPair_d M t b q ∧ KPair_d N t' b' q' ∧
      Rd_entry_d t A F ∧ Rd_entry_d t' A' F' ∧ e.map A = f.map A' := by
  obtain ⟨t,A,tp,_,r,out⟩ := u.lookup Z bg
  obtain ⟨t',A',tp',_,r',out'⟩ := v.lookup W bg'
  refine ⟨t,A,t',A',tp,tp',r,r',output_answer_images_eq Z W ZT e f re out out' ?_⟩
  intro x y xr yr xe
  let η := boundedFilterEnv Γ b R
  let η' := boundedFilterEnv Γ' b' R'
  have env : image_env_l e.map η = image_env_l f.map η' :=
    (Env.mk.injEq ..).mpr ⟨funext (Fin.cases ge (fun _ => be)),funext fun _ => re⟩
  have push : image_env_l e.map (η.push x) = image_env_l f.map (η'.push y) := by
    rw [image_env_push_l,image_env_push_l,env,xe]
  have test : φ.toUnarySchema.denote η x ↔ φ.toUnarySchema.denote η' y := by
    simp only [schema_eval]
    exact (delta0_image_l e.map e.inj e.full φ.delta0 (η.push x)).trans
      (push.symm ▸ (delta0_image_l f.map f.inj f.full φ.delta0 (η'.push y)).symm)
  exact (query_of_bounded_filter_code Z φ.toUnarySchema c (u.code b bg) x).trans
    ((and_iff_right xr).trans (test.trans ((and_iff_right yr).symm.trans
      (query_of_bounded_filter_code W φ.toUnarySchema c' (v.code b' bg') y).symm)))

end PairLookup
namespace OrdinaryMeasures
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z gen
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (eg : ∀ z, Gval_d M P U P G z (e.map z))

include hi gen eg in
/-- One query index and table in the actual derived model. For every
pointclass parameter, the actual row of that fixed column has a
Wilson birth witness in the full ordinary collapse. Only the negative
filter column is certified, not arbitrary queries or arbitrary filters. -/
theorem negative_filter_column_has_wilson_births
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) (pc : Wd_proper_d I)
    (sc : UltimateL.Intro.SupercompactAt I δ) (hw : M.IsOmega w) (wd : M.mem w δ)
    {R Γ S : E.Domain} (real : Baire_d J (e.map w) R)
    (top : TopGamma (M:=E) (e.map w) R Γ) (seed : Seed (M:=E) Γ R S) :
    let L := relativeModel ZE S
    let W := la_model_zf_l S ZE seed.transitive
    ∃ β Q D F q : L.Domain,
      BoundedFilterColumn W negativeFilter.toUnarySchema (seed.real ZE) (gamma ZE seed) β Q D F q ∧
      ∀ b : L.Domain, L.mem b (gamma ZE seed) → ∀ t A : L.Domain, KPair_d L t b q →
        Rd_entry_d t A F → HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A.val := by
  let L := relativeModel ZE S
  let W := la_model_zf_l S ZE seed.transitive
  have inner := la_inner_l ZE seed.transitive
  let j : FullMap L E := ⟨Subtype.val,inner.inj,inner.full⟩
  have params := Parameters.pull inner (r:=seed.real ZE) (b:=gamma ZE seed) (parameters ZE real top)
  have cover (x : L.Domain) : L.mem x (seed.real ZE) ↔
      ∃ B, L.mem B (gamma ZE seed) ∧ L.mem x B :=
    ⟨fun xr => ⟨seed.real ZE,params.all,xr⟩,fun ⟨B,Bg,xB⟩ => params.subsets B Bg x xB⟩
  obtain ⟨β,Q,D,F,q,col⟩ := relative_catalog_with_filter_column ZE negativeFilter.toUnarySchema real top seed
  refine ⟨β,Q,D,F,q,col,?_⟩
  intro b bg t A tp hit
  have out := (col.read b q t A bg col.column tp).mp hit
  have read (x : L.Domain) : L.mem x A ↔ L.mem x (seed.real ZE) ∧ ¬ L.mem x b := by
    exact (out x).trans (and_congr_right fun xr =>
      (negative_filter_query_is_complement W cover (col.code b bg) x).trans (and_iff_right xr))
  have neg (x : E.Domain) : E.mem x A.val ↔ E.mem x R ∧ ¬ E.mem x b.val := by
    constructor
    · intro h
      obtain ⟨y,yA,rfl⟩ := (j.full A x).mp h
      obtain ⟨yr,yb⟩ := (read y).mp yA
      exact ⟨j.mem.mpr yr,fun hy => yb (j.mem.mp hy)⟩
    · rintro ⟨h,n⟩
      obtain ⟨y,yr,rfl⟩ := (j.full (seed.real ZE) x).mp h
      exact j.mem.mpr ((read y).mpr ⟨yr,fun yb => n (j.mem.mpr yb)⟩)
  have birth := (hom_star_iff_mem_gamma C hi gen e eg count pc sc hw wd real top b.val).mpr (j.mem.mpr bg)
  exact hom_star_complement C hi gen e count real neg birth

end OrdinaryMeasures

#print axioms OrdinaryMeasures.negative_filter_column_has_wilson_births
#print axioms bounded_filter_one_code_for_pointclass
#print axioms bounded_catalog_with_filter_column
#print axioms relative_catalog_with_filter_column
#print axioms BoundedFilterColumn.lookup
#print axioms BoundedFilterColumn.row_value
#print axioms paired_bounded_filter_catalog_lookup
end UltimateL.Intro.WeakCollapse
