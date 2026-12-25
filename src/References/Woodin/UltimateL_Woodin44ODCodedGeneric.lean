import UltimateL_Woodin44ODGenericReal
import YesMetaZFC.SetTheory.KP.Ordinal
/-! Actual ordinal presentation of the local OD[p] forcing for the fixed-Q
Chan–Jackson argument. No assumption that the real space or its
OD subsets are themselves hereditarily OD. The small helper for the
minimum OD index specializes the existing relative-OD ordinal-code
construction from GHWoodinLocalCodeBound, without its unrelated
collapse/scale dependencies. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_predicate GhCjODMin / ghCjODMin_m (p x q) in M using J :=
  ⟪Ob_eval_d(q,p,x) ∧ ∀ r ∈ q, ¬ Ob_eval_d(r,p,x)⟫

include Z in
private theorem cj_eval_ord {q p x : M.Domain} (h : Ob_eval_d J q p x) :
    M.IsOrdinal q := h.elim fun _ h => od_eval_ordinal_l J Z h.1

private theorem cj_min_exists {p x : M.Domain} (h : Ob_d p x) :
    ∃ q, GhCjODMin Z p x q := by
  obtain ⟨a,ha⟩ := (ob_code_l J Z).mp h
  let φ : UnarySchema 2 := ⟨closedₛ ob_eval_m .newest (.bound 1) (.bound 2)⟩
  let ρ : Env M 2 := ⟨fun i => [p,x].get i,fun _ => p⟩
  have sat q : φ.denote ρ q ↔ Ob_eval_d J q p x := by
    simp only [φ,schema_eval,ob_eval_sat_l J Z.1]
    rfl
  obtain ⟨q,_,hq,hm⟩ := ZF.ordinal_min_l Z φ ρ (cj_eval_ord Z ha) ((sat a).mpr ha)
  exact ⟨q,(sat q).mp hq,fun r hr he => hm r hr ((sat r).mpr he)⟩

private theorem cj_min_unique {p x q r : M.Domain}
    (h : GhCjODMin Z p x q) (g : GhCjODMin Z p x r) : q = r := by
  rcases KP.ordinal_trichotomy_l K (cj_eval_ord Z h.1) (cj_eval_ord Z g.1) with e|lt|gt
  · exact e
  · exact (g.2 q lt h.1).elim
  · exact (h.2 r gt g.1).elim


/-- The actual choice of the least relative OD ordinal, uniform in a
set of relative-OD objects. No choice across non-OD objects. -/
private theorem cj_od_index {p A : M.Domain}
    (a : ∀ x, M.mem x A → Ob_d p x) :
    ∃ B F, (∀ q, M.mem q B → M.IsOrdinal q) ∧
      M.IsSetInjectionFromTo J F A B ∧ M.IsSetSurjectiveOnto J F A B ∧
      ∀ x q, Rd_entry_d x q F ↔ M.mem x A ∧ GhCjODMin Z p x q := by
  obtainₛ (via [cj_min_unique Z]) B,b := ⟪x ∈ A ↦ q | GhCjODMin(p,x,q)⟫ using J
  case total => exact fun x hx => cj_min_exists Z (a x hx)
  obtainₛ (point) F,ff,read := ⟪x ∈ A ↦ q ∈ B | GhCjODMin(p,x,q)⟫ using J
  case value =>
    intro x xa
    obtain ⟨q,h⟩ := cj_min_exists Z (a x xa)
    exact ⟨q,(b q).mpr ⟨x,xa,h⟩,h,fun r k => cj_min_unique Z h k⟩
  refine ⟨B,F,?_,⟨ff,fun x y q xq yq => ob_eval_unique_l J Z
    ((read x q).mp xq).2.1 ((read y q).mp yq).2.1⟩,fun q qb => ?_,read⟩
  · intro q qb
    obtain ⟨x,xa,h⟩ := (b q).mp qb
    exact cj_eval_ord Z h.1
  · obtain ⟨x,xa,h⟩ := (b q).mp qb
    exact ⟨x,xa,(read x q).mpr ⟨xa,h⟩⟩


set_predicate GhCjCodePool / ghCjCodePool_m (p X I) in M using Z, Z.1, J :=
  ⟪∀ i, i ∈ I ↔ ∃ A, GhODNonempty(p,X,A) ∧ GhCjODMin(p,A,i)⟫
set_predicate GhCjFamily / ghCjFamily_m (p D F) in M using Z, Z.1, J :=
  ⟪∀ A, A ∈ F ↔ ∃ i ∈ D, GhCjODMin(p,A,i)⟫
set_predicate GhCjStronger / ghCjStronger_m (p i j) in M using Z, Z.1, J :=
  ⟪∃ A B, GhCjODMin(p,A,i) ∧ GhCjODMin(p,B,j) ∧ A ⊆ B⟫

include Z
/-- An OD set of ordinal codes is actually in the relative HOD. -/
private theorem cj_codes_hereditary {p I : M.Domain} (o : Ob_d p I)
    (oi : ∀ i, M.mem i I → M.IsOrdinal i) : Hb_d p I := by
  obtain ⟨U,u,iU⟩ := KPi.transitive_cover_l (ZF.models_kpi_l Z) I
  obtain ⟨β,b,read⟩ := KP.ordinal_part_l K u
  have sub (x) (xi : M.mem x I) := (read x).mpr ⟨u I iU x xi,oi x xi⟩
  obtainₛ T,t := ⟪β ∪ {I}⟫
  have tr : M.TransitiveSet T := by
    intro x xt y yx
    exact (t y).mpr (.inl (((t x).mp xt).elim (fun h => b.transitive x h y yx)
      (fun h => sub y (h ▸ yx))))
  exact ⟨T,tr,(t I).mpr (.inr rfl),fun x xt => oa_bracket_l.mpr (((t x).mp xt).elim
    (fun h => ob_ordinal_l Z p (b.mem h)) (fun h => h ▸ o))⟩

/-- A set of genuine codes in HOD[p] and the literal filter for every
point in the local space, meeting all HOD[p]-coded dense subsets.
The filter reads membership in each given OD condition exactly. -/
theorem gh_vopenka_hod_coded_filters {p X : M.Domain} (ox : Ob_d p X) :
    ∃ I, Hb_d p I ∧ GhCjCodePool Z p X I ∧
    ∀ x, M.mem x X → ∃ F, (∀ i, M.mem i F ↔ M.mem i I ∧
      ∃ B, GhCjODMin Z p B i ∧ M.mem x B) ∧
      ∀ D, Hb_d p D → M.MemberSubset D I →
        (∀ i, M.mem i I → ∃ j, M.mem j D ∧ GhCjStronger Z p j i) →
        ∃ j, M.mem j F ∧ M.mem j D := by
  obtain ⟨O,oo,pts⟩ := gh_vopenka_all_points Z ox
  obtain ⟨I,H,ords,fn,sur,rd⟩ := cj_od_index Z (p:=p)
    (fun A (h : M.mem A O) => ((oo A).mp h).1)
  have ilaw : GhCjCodePool Z p X I := by
    intro i
    constructor
    · intro ii
      obtain ⟨A,ao,ai⟩ := sur i ii
      exact ⟨A,(oo A).mp ao,((rd A i).mp ai).2⟩
    · rintro ⟨A,oa,ai⟩
      exact fn.1.output_mem_of_pairMember ((rd A i).mpr ⟨(oo A).mpr oa,ai⟩)
  have oi : Ob_d p I := by
    let φ : UnarySchema 2 := ⟨closedₛ ghCjCodePool_m (.bound 1) (.bound 2) .newest⟩
    let ρ : Env M 2 := ⟨fun i => [p,X].get i,fun _ => p⟩
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_parameter_l Z p) (Fin.cases ox (fun i => i.elim0)))
    intro V
    have spec : φ.denote ρ V ↔ GhCjCodePool Z p X V := by
      simp only [φ,schema_eval,ghCjCodePool_sat_l Z]; rfl
    exact spec.trans ⟨fun h => Z.1.eq_of_same_members V I fun x => (h x).trans (ilaw x).symm,
      fun e => e.symm ▸ ilaw⟩
  refine ⟨I,cj_codes_hereditary Z oi ords,ilaw,?_⟩
  intro x xx
  obtain ⟨G,g,_,_,_,hit⟩ := pts x xx
  obtainₛ F,fr := ⟪i ∈ I | ∃ B, GhCjODMin(p,B,i) ∧ x ∈ B⟫ using J
  refine ⟨F,fr,?_⟩
  intro D hd dI dense
  obtain ⟨U,uu,do'⟩ := (hb_statement_l Z).mp hd
  have od := do' D uu.2.1
  obtainₛ A,ar := ⟪a ∈ O | ∃ i ∈ D, GhCjODMin(p,a,i)⟫ using J
  have law : GhCjFamily Z p D A := by
    intro V
    refine (ar V).trans ⟨And.right,?_⟩
    rintro ⟨i,id,vi⟩
    obtain ⟨W,ow,wi⟩ := (ilaw i).mp (dI i id)
    obtain rfl : V=W := ob_eval_unique_l J Z vi.1 wi.1
    exact ⟨(oo V).mpr ow,i,id,vi⟩
  have ao : Ob_d p A := by
    let φ : UnarySchema 2 := ⟨closedₛ ghCjFamily_m (.bound 1) (.bound 2) .newest⟩
    let ρ : Env M 2 := ⟨fun i => [p,D].get i,fun _ => p⟩
    apply ob_closed_l Z p φ ρ (Fin.cases (ob_parameter_l Z p) (Fin.cases od (fun i => i.elim0)))
    intro V
    have spec : φ.denote ρ V ↔ GhCjFamily Z p D V := by
      simp only [φ,schema_eval,ghCjFamily_sat_l Z]; rfl
    exact spec.trans ⟨fun h => Z.1.eq_of_same_members V A fun b => (h b).trans (law b).symm,
      fun e => e.symm ▸ law⟩
  obtain ⟨B,bg,ba⟩ := hit A ao (fun B ba => ((ar B).mp ba).1) (by
    intro B bo
    obtain ⟨i,ii,bi⟩ := fn.1.2.2 B bo
    obtain ⟨j,jd,C,B',cj,bi',sub⟩ := dense i ii
    obtain rfl : B=B' := ob_eval_unique_l J Z ((rd B i).mp bi).2.1 bi'.1
    exact ⟨C,(law C).mpr ⟨j,jd,cj⟩,sub⟩)
  obtain ⟨j,jd,bj⟩ := (law B).mp ba
  exact ⟨j,(fr j).mpr ⟨dI j jd,B,bj,((g B).mp bg).2⟩,jd⟩


/-- API for subsequent genuine cylinder conditions. -/
theorem gh_cj_od_minimum {p A : M.Domain} (h : Ob_d p A) :
    ∃ i, GhCjODMin Z p A i := cj_min_exists Z h

theorem gh_cj_od_minimum_unique {p A i j : M.Domain}
    (h : GhCjODMin Z p A i) (g : GhCjODMin Z p A j) : i=j :=
  cj_min_unique Z h g

#print axioms gh_vopenka_hod_coded_filters
end UltimateL.Intro.RankMarker
