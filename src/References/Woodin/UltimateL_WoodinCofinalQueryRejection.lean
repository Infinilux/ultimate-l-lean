import UltimateL_WoodinPositiveQueryStages
import YesMetaZFC.SetTheory.Pmax.Hull.ProjectionRank
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! # Cofinal rejection witnesses for a projected query
For a positive matrix φ (which may itself have real quantifiers) we read
∃y ¬φ(y,v) by absence of a branch on a real row in a proper stage.
The tree of each stage is fixed before the outer parameter tuple, the
witness and the requested lower bound. No complement tree is asserted. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u

/-- A set-sized rejection certificate: the exact row section and a decreasing
ordinal-valued function whose range equals its ordinal bound. Thus the
bound is an image of the section's nodes, not an unsupported external
well-foundedness assertion. -/
def RankedQuerySection {D : Structure.{u}} (W : D.Models ZF) (w Q T r : D.Domain) : Prop :=
  ∃ L α f : D.Domain, Mh_section_d w Q T r L ∧ Cg_rank_d w Q L α f ∧
    D.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP W)) f L α

theorem ranked_query_section_iff {D : Structure.{u}} (CD : D.Models ZFC) {w Q F T r : D.Domain}
    (hw : D.IsOmega w) (fs : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) w Q F)
    (ht : Tree_d F T) (fr : Fn0_d w w r) :
    RankedQuerySection (ZFC.models_zf_l CD) w Q T r ↔
      ¬ Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) w w Q F T r := by
  let W := ZFC.models_zf_l CD
  let I₀ := kp_pair_l (ZF.modelsKP W)
  constructor
  · rintro ⟨L,α,f,sec,rank,_⟩ ⟨q,p⟩
    have br := (mh_branch_iff_l W hw fs).mpr p
    exact rank.no_branch_l W hw fs (sec.tree_l W fs ht) p.1 ((sec.branch_l W hw fs p.1 fr).mpr br)
  · intro no
    obtain ⟨L,sec⟩ := mh_section_exists_l W.1 (ZF.separates_l W) w Q T r
    obtain ⟨α,f,rank,onto⟩ := tree_rank_onto_l W hw (ZFC.dc_l I₀ CD hw) fs (sec.tree_l W fs ht)
      (fun q fq br => no ⟨q,(mh_branch_iff_l W hw fs).mp ((sec.branch_l W hw fs fq fr).mp br)⟩)
    exact ⟨L,α,f,sec,rank,onto⟩

/-- One internal cardinal bounds every onto section rank for this tree,
simultaneously for all real inputs. No countability of the alphabet is
needed: each section embeds into the node set and maps onto its rank. -/
theorem query_rank_ceiling {D : Structure.{u}} (CD : D.Models ZFC) (w Q T : D.Domain) :
    ∃ κ, D.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) κ ∧
      ∀ r L α f, Mh_section_d w Q T r L → Cg_rank_d w Q L α f →
        D.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) f L α → D.mem α κ := by
  let W := ZFC.models_zf_l CD
  let I₀ := kp_pair_l (ZF.modelsKP W)
  obtain ⟨μ,card,bijection⟩ := ZFC.cardinal_rep_l I₀ CD T
  obtain ⟨g,gi⟩ := bijection.symm W I₀
  obtain ⟨κ,succ,_⟩ := ZF.cardinalSuccessor_existsUnique W I₀ card.1
  refine ⟨κ,succ.1,?_⟩
  intro r L α f sec rank onto
  obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection W I₀ sec.1
  exact ZF.cardinal_succ_mem_l I₀ W succ rank.ordinal
    (ZF.ordinal_image_bound_l I₀ W card.1 (ZF.exists_compositionInjection W I₀ hi gi.1)
      (fn0_function_l (ZF.modelsKP W) rank.function) onto)

namespace OrdinaryMeasures
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
local_alias "E" => extension_l M Z P U P G
variable (lev : Levy Z w δ K P U) (gen : Generic_d M P U P G)
local_alias "ZE" => preserves_zf_l (Levy.poset Z lev) Z gen
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (ec : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

include lev gen ec in
/-- Capture all coordinates together, including reals which are not ground
reals. A single packed real is captured, then its actual finite row is
decoded and checked upstairs. -/
theorem real_row_after_stage (s : Stage) (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {n : Nat} (v : Fin n → E.Domain) (reals : ∀ i, Fn0_d (e.map w) (e.map w) (v i)) :
    ∃ t : Stage, M.MemberSubset s.α t.α ∧ ∃ u : Fin n → t.model.Domain,
      (∀ i, Fn0_d (t.j.map w) (t.j.map w) (u i)) ∧ t.i.map ∘ u = v := by
  obtain ⟨N,digits⟩ := npair_exists_l I Z hw
  have dgE := kq_digits_image_l Z ZE e.map e.inj e.full digits
  obtain ⟨r,rv⟩ := kq_raw_encode_l ZE dgE v reals
  obtain ⟨t,le,y,fy,hy⟩ := real_after_stage lev gen ec s hw wd reg sl rv.real_l.1
  let W := ZFC.models_zf_l t.zfc
  have dt := kq_digits_image_l Z W t.j.map t.j.inj t.j.full digits
  obtain ⟨u,ur⟩ := kq_raw_decode_l W dt fy n
  have up : Kq_raw_d J (e.map w) (e.map N) (t.i.map ∘ u) r := by
    simpa only [t.square,hy] using hc_query_pack_image t.zfc ZE t.i dt ur
  refine ⟨t,le,u,ur.real_l.2,funext fun i => ?_⟩
  let idE := FullMap.identity E
  obtain ⟨f,_,slot⟩ := kq_slot_l ZE dgE i
  exact (slot E ZE idE.map idE.inj idE.full (t.i.map ∘ u) r up).unique_l J ZE.1
    (slot E ZE idE.map idE.inj idE.full v r rv)

/-- Data, not a mere existence predicate: the tree and the finite-row
coding convention can be chosen before the row or the witness. -/
structure FixedStageQuery (t : Stage) (A S : E.Domain) {n : Nat} (φ : Rt_form_m n) where
  N : t.model.Domain
  H : t.model.Domain
  Q : t.model.Domain
  F : t.model.Domain
  T : t.model.Domain
  ceiling : t.model.Domain
  cardinal : t.model.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) ceiling
  ranks_lt : ∀ r L α f, Mh_section_d (t.j.map w) Q T r L → Cg_rank_d (t.j.map w) Q L α f →
    t.model.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) f L α → t.model.mem α ceiling
  digits : Npair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) N
  product : t.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) Q (t.j.map w) H
  words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) Q F
  tree : Tree_d F T
  read : ∀ (v : Fin n → t.model.Domain) r,
    Kq_raw_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) N v r →
    (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.zfc))) (t.j.map w) (t.j.map w) Q F T r ↔
      Rt_truth_d A S φ (t.i.map ∘ v))

include lev gen ec in
theorem hom_star_cofinal_query_rejection (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ) {A : E.Domain}
    (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A) :
    ∃ S : E.Domain, Baire_d J (e.map w) S ∧ ∃ s : Stage,
      ∀ {n : Nat} {φ : Rt_form_m (n+1)}, HcPositiveMatrix φ →
        ∃ d : (t : {t : Stage // M.MemberSubset s.α t.α}) → FixedStageQuery C e t.val A S φ,
          ∀ (floor : Stage), M.MemberSubset s.α floor.α →
            ∀ (v : Fin n → E.Domain), (∀ i, E.mem (v i) S) →
              (Rt_truth_d A S (.existsR (.neg φ)) v ↔
                ∃ t : {t : Stage // M.MemberSubset s.α t.α}, M.MemberSubset floor.α t.val.α ∧
                  ∃ (u : Fin (n+1) → t.val.model.Domain) (r : t.val.model.Domain),
                    Kq_raw_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l t.val.zfc))) (t.val.j.map w) (d t).N u r ∧
                    (∀ i : Fin n, t.val.i.map (u i.succ) = v i) ∧
                    RankedQuerySection (ZFC.models_zf_l t.val.zfc) (t.val.j.map w) (d t).Q (d t).T r) := by
  classical
  obtain ⟨S,ba,s,catalog⟩ := hom_star_positive_catalog_at_later_stages C lev gen e ec hw wd reg sl hom
  refine ⟨S,ba,s,?_⟩
  intro n φ pf
  let Tail := {t : Stage // M.MemberSubset s.α t.α}
  have found (t : Tail) : Nonempty (FixedStageQuery C e t.val A S φ) := by
    obtain ⟨_,_,R,X,N,br,_,dg,_,all⟩ := catalog t.val t.property
    obtain ⟨shared,truth⟩ := all pf
    obtain ⟨H,Q,F,T,p,fs,ht,lo,_⟩ := shared
    obtain ⟨κ,card,lt⟩ := query_rank_ceiling t.val.zfc (t.val.j.map w) Q T
    refine ⟨⟨N,H,Q,F,T,κ,card,lt,dg,p,fs,ht,fun u r raw => (lo u r raw).trans (truth u (fun i => ?_))⟩⟩
    exact (br.2 _).mpr (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l t.val.zfc)) (raw.real_l.2 i))
  let d := fun t : Tail => Classical.choice (found t)
  refine ⟨d,?_⟩
  intro floor after v vr
  constructor
  · rintro ⟨y,hy,absent⟩
    let row : Fin (n+1) → E.Domain := Fin.cases y v
    have values : ∀ i, E.mem (row i) S := Fin.cases hy vr
    obtain ⟨t,le,u,fu,eq⟩ := real_row_after_stage C lev gen e ec floor hw wd reg sl row
      (fun i => fn0_of_function_l (ZF.modelsKP ZE) ((ba.2 _).mp (values i)))
    let t' : Tail := ⟨t,fun x hx => le x (after x hx)⟩
    obtain ⟨r,raw⟩ := kq_raw_encode_l (ZFC.models_zf_l t.zfc) (d t').digits u fu
    have hwₜ := image_omega_kp_l t.j.map t.j.inj t.j.full Z (ZF.modelsKP (ZFC.models_zf_l t.zfc)) hw
    refine ⟨t',le,u,r,raw,fun i => congrFun eq i.succ,
      (ranked_query_section_iff t.zfc hwₜ (d t').words (d t').tree raw.real_l.1).mpr (fun branch => ?_)⟩
    have hit : Rt_truth_d A S φ (t.i.map ∘ u) := ((d t').read _ _ raw).mp branch
    rw [eq] at hit
    exact absent hit
  · rintro ⟨t,_,u,r,raw,tail,rank⟩
    have hwₜ := image_omega_kp_l t.val.j.map t.val.j.inj t.val.j.full Z (ZF.modelsKP (ZFC.models_zf_l t.val.zfc)) hw
    have no := (ranked_query_section_iff t.val.zfc hwₜ (d t).words (d t).tree raw.real_l.1).mp rank
    have moved : Fn0_d (e.map w) (e.map w) (t.val.i.map (u 0)) := by
      simpa only [t.val.square] using
        (rq_fn_image_l (ZFC.models_zf_l t.val.zfc) ZE t.val.i.map t.val.i.inj t.val.i.full _ _ _).mp (raw.real_l.2 0)
    have shape : t.val.i.map ∘ u = Fin.cases (t.val.i.map (u 0)) v := by
      funext i
      exact Fin.cases rfl tail i
    refine ⟨t.val.i.map (u 0),(ba.2 _).mpr (fn0_function_l (ZF.modelsKP ZE) moved),fun good => ?_⟩
    exact no (((d t).read _ _ raw).mpr (shape.symm ▸ good))

include lev gen ec in
/-- For the actual checked image of one birth-stage query tree, the same
*ground ordinal* bounds rejection certificates at all rows of the full
collapse, including those not in the birth stage. This does not make
the rank assignment an old name or an ordinal sequence. -/
theorem hom_star_full_query_rank_bound (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ) {A : E.Domain}
    (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A) :
    ∃ S : E.Domain, Baire_d J (e.map w) S ∧ ∃ s : Stage, ∃ N : s.model.Domain,
      Npair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) N ∧
      ∀ {n : Nat} {φ : Rt_form_m n}, HcPositiveMatrix φ →
        ∃ H Q F T : s.model.Domain, ∃ κ : M.Domain, M.IsOrdinal κ ∧ E.IsCardinal J (e.map κ) ∧
          s.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) Q (s.j.map w) H ∧
          Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) Q F ∧ Tree_d F T ∧
          ∀ (v : Fin n → E.Domain) r, Kq_raw_d J (e.map w) (s.i.map N) v r →
            (¬ Rt_truth_d A S φ v ↔ ∃ L α f, E.mem α (e.map κ) ∧
              Mh_section_d (e.map w) (s.i.map Q) (s.i.map T) r L ∧
              Cg_rank_d (e.map w) (s.i.map Q) L α f ∧ E.IsSetSurjectiveOnto J f L α) := by
  obtain ⟨S,ba,s,_,_,N,_,dg,trees⟩ := hom_star_positive_shared_trees C lev gen e ec hw wd reg sl hom
  let CE := preserves_zfc_l (Levy.poset Z lev) C gen
  have he := image_omega_kp_l e.map e.inj e.full Z (ZF.modelsKP ZE) hw
  refine ⟨S,ba,s,N,dg,?_⟩
  intro n φ pos
  obtain ⟨H,Q,F,T,p,fs,ht,_,up⟩ := trees pos
  obtain ⟨κ₁,card,lt⟩ := query_rank_ceiling CE (e.map w) (s.i.map Q) (s.i.map T)
  obtain ⟨κ,ord,eq⟩ := every_ordinal_old Z (Levy.poset Z lev) gen e ec card.1
  subst κ₁
  have we := image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP (ZFC.models_zf_l s.zfc)) hw
  have fe : Fseq_space_d J (e.map w) (s.i.map Q) (s.i.map F) := by
    have hw' := image_omega_kp_l s.i.map s.i.inj s.i.full (ZFC.models_zf_l s.zfc) (ZF.modelsKP ZE) we
    simpa only [s.square] using image_fseq_l (ZFC.models_zf_l s.zfc) ZE s.i.map s.i.inj s.i.full we hw' fs
  have te := image_tree_l s.i.map s.i.inj s.i.full ht
  refine ⟨H,Q,F,T,κ,ord,card,p,fs,ht,?_⟩
  intro v r raw
  have exactRead : Tp_projection_d J (e.map w) (e.map w) (s.i.map Q) (s.i.map F) (s.i.map T) r ↔
      Rt_truth_d A S φ v := by
    simpa only [s.square] using up v r (by simpa only [s.square] using raw)
  have neg := ranked_query_section_iff CE he fe te raw.real_l.1
  constructor
  · intro no
    obtain ⟨L,α,f,sec,rank,onto⟩ := neg.mpr fun branch => no (exactRead.mp branch)
    exact ⟨L,α,f,lt r L α f sec rank onto,sec,rank,onto⟩
  · rintro ⟨L,α,f,_,sec,rank,onto⟩ yes
    exact (neg.mp ⟨L,α,f,sec,rank,onto⟩) (exactRead.mpr yes)

#print axioms hom_star_full_query_rank_bound

#print axioms query_rank_ceiling
#print axioms ranked_query_section_iff
#print axioms real_row_after_stage
#print axioms hom_star_cofinal_query_rejection
end OrdinaryMeasures
end UltimateL.Intro.WeakCollapse
