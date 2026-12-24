import UltimateL_WoodinGHSlidingStability
import UltimateL_WoodinGHReadyLocalTruth

/-! Preserve the actual rank certificate and the actual assignment
space on a directed sliding hull. Only the bounded matrix at each
point crosses the nontransitive hull; the universal certificate is
recovered after the genuine Mostowski collapse. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z

noncomputable def ghSlideRankMatrix : Formula 1 5 :=
  vc_matrix_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

theorem gh_slide_rank_matrix_closed : ghSlideRankMatrix.FreeClosed :=
  vc_matrix_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl

theorem gh_slide_rank_matrix_delta : ghSlideRankMatrix.IsDelta0 := vc_matrix_delta_l ..

noncomputable def ghSlidingRankQueries : Lr_family :=
  ghPureQueries ghSlideRankMatrix gh_slide_rank_matrix_closed

noncomputable def ghSlideFnMatrix : Formula 1 3 :=
  fn0_m (.bound 0) (.bound 1) (.bound 2)

theorem gh_slide_fn_matrix_closed : ghSlideFnMatrix.FreeClosed :=
  fn0_m_freeClosed _ _ _ rfl rfl rfl

theorem gh_slide_fn_matrix_delta : ghSlideFnMatrix.IsDelta0 := fn0_delta_l ..

noncomputable def ghSlidingFnQueries : Lr_family :=
  ghPureQueries ghSlideFnMatrix gh_slide_fn_matrix_closed

variable {S β U H T L : M.Domain}

include Z in
set_option maxHeartbeats 1250000 in
/-- For a fixed bounded formula, its finite witness family suffices
for exact agreement between the directed hull and the upper level. -/
theorem gh_sliding_delta_agreement
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (sU : M.mem S U) (sub : M.MemberSubset H U) (sH : M.mem S H)
    {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (bounded : φ.IsDelta0)
    (cover : GhSlidingQueryCover S β U H (ghPureQueries φ cl))
    (ρ : Env (rt_model_l H ⟨⟨S,sH⟩⟩) n) :
    Formula.satisfies ρ φ ↔
      Formula.satisfies (image_env_l (ghHullInc sub ⟨⟨S,sH⟩⟩ ⟨⟨S,sU⟩⟩) ρ) φ := by
  have close := gh_directed_query_hull sub sH sU cover
    (fun q hq => gh_positive_query_stable Z (gh_positive_queries_pos (.bounded bounded) cl q hq) lim trS up sU)
  exact gh_local_fragment_agreement sub ⟨⟨S,sH⟩⟩ ⟨⟨S,sU⟩⟩ φ cl close ρ

include Z in
private theorem gh_sliding_delta_through_collapse
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (sU : M.mem S U) (sub : M.MemberSubset H U) (sH : M.mem S H)
    {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (bounded : φ.IsDelta0)
    (cover : GhSlidingQueryCover S β U H (ghPureQueries φ cl))
    (iso : Mc_iso_d H T L) (tt : M.TransitiveSet T) (sT : M.mem S T)
    (ρ : Env (rt_model_l H ⟨⟨S,sH⟩⟩) n) (η : Env (rt_model_l T ⟨⟨S,sT⟩⟩) n)
    (map : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val L) :
    Formula.satisfies (image_env_l Subtype.val (image_env_l (ghHullInc sub ⟨⟨S,sH⟩⟩ ⟨⟨S,sU⟩⟩) ρ)) φ ↔
      Formula.satisfies (image_env_l Subtype.val η) φ := by
  have tu := ja_transitive_l S K₁ trS up.2
  have toU := gh_sliding_delta_agreement Z lim trS up sU sub sH φ cl bounded cover ρ
  have toT := iso.toMc_map_d.formula_l ⟨⟨S,sH⟩⟩ ⟨⟨S,sT⟩⟩ φ cl ρ η map
  exact (rt_model_delta_l tu _ bounded _).symm.trans
    (toU.symm.trans (toT.trans (rt_model_delta_l tt _ bounded η)))

include Z in
set_option maxHeartbeats 1900000 in
/-- Re-read the old certificate pointwise after the collapse. The
original certificate range and history need only be retained parameters. -/
theorem gh_sliding_rank_collapse {α X B F α' X' B' F' : M.Domain}
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (sU : M.mem S U) (sub : M.MemberSubset H U) (sH : M.mem S H)
    (cover : GhSlidingQueryCover S β U H ghSlidingRankQueries)
    (iso : Mc_iso_d H T L) (tt : M.TransitiveSet T) (sT : M.mem S T)
    (αmap : Rd_entry_d α α' L) (Xmap : Rd_entry_d X X' L)
    (Bmap : Rd_entry_d B B' L) (Fmap : Rd_entry_d F F' L)
    (rank : ∀ t, M.mem t U → Vc_d α X B F t) :
    Vr_d T α' X' := by
  let hn : Nonempty {y // M.mem y H} := ⟨⟨S,sH⟩⟩
  let un : Nonempty {y // M.mem y U} := ⟨⟨S,sU⟩⟩
  let tn : Nonempty {y // M.mem y T} := ⟨⟨S,sT⟩⟩
  let inc := ghHullInc sub hn un
  refine ⟨B',F',(iso.function.bound_l Bmap).2,(iso.function.bound_l Fmap).2,?_⟩
  intro t' ht'
  obtain ⟨t,tmap⟩ := iso.onto t' ht'
  have ht := (iso.function.bound_l tmap).1
  let ρ : Env (rt_model_l H hn) 5 :=
    ⟨fun i => [⟨α,(iso.function.bound_l αmap).1⟩,⟨X,(iso.function.bound_l Xmap).1⟩,
      ⟨B,(iso.function.bound_l Bmap).1⟩,⟨F,(iso.function.bound_l Fmap).1⟩,⟨t,ht⟩].get i,fun _ => ⟨S,sH⟩⟩
  let η : Env (rt_model_l T tn) 5 :=
    ⟨fun i => [⟨α',(iso.function.bound_l αmap).2⟩,⟨X',(iso.function.bound_l Xmap).2⟩,
      ⟨B',(iso.function.bound_l Bmap).2⟩,⟨F',(iso.function.bound_l Fmap).2⟩,⟨t',ht'⟩].get i,fun _ => ⟨S,sT⟩⟩
  have map : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val L :=
    Fin.cases αmap (Fin.cases Xmap (Fin.cases Bmap (Fin.cases Fmap (Fin.cases tmap (fun i => i.elim0)))))
  let ρM := image_env_l Subtype.val (image_env_l inc ρ)
  let ηM := image_env_l Subtype.val η
  have readU : Formula.satisfies ρM ghSlideRankMatrix ↔ Vc_d α X B F t :=
    vc_matrix_sat_l K ρM (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have readT : Formula.satisfies ηM ghSlideRankMatrix ↔ Vc_d α' X' B' F' t' :=
    vc_matrix_sat_l K ηM (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have carry := gh_sliding_delta_through_collapse Z lim trS up sU sub sH ghSlideRankMatrix
    gh_slide_rank_matrix_closed gh_slide_rank_matrix_delta cover iso tt sT ρ η map
  exact readT.mp (carry.mp (readU.mpr (rank t (sub t ht))))

include Z in
set_option maxHeartbeats 1900000 in
/-- Membership in the transported assignment set is equivalent to
being an actual source-to-value function at every point of the collapse. -/
theorem gh_sliding_assignments_collapse {w X E w' X' E' : M.Domain}
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (sU : M.mem S U) (sub : M.MemberSubset H U) (sH : M.mem S H)
    (cover : GhSlidingQueryCover S β U H ghSlidingFnQueries)
    (iso : Mc_iso_d H T L) (tt : M.TransitiveSet T) (sT : M.mem S T)
    (wmap : Rd_entry_d w w' L) (Xmap : Rd_entry_d X X' L) (Emap : Rd_entry_d E E' L)
    (assign : GhRelativeAssignments Z U w X E) :
    GhRelativeAssignments Z T w' X' E' := by
  let hn : Nonempty {y // M.mem y H} := ⟨⟨S,sH⟩⟩
  let un : Nonempty {y // M.mem y U} := ⟨⟨S,sU⟩⟩
  let tn : Nonempty {y // M.mem y T} := ⟨⟨S,sT⟩⟩
  let inc := ghHullInc sub hn un
  refine ⟨(iso.function.bound_l Emap).2,?_⟩
  intro h' hh'
  obtain ⟨h,hmap⟩ := iso.onto h' hh'
  have hh := (iso.function.bound_l hmap).1
  let ρ : Env (rt_model_l H hn) 3 :=
    ⟨fun i => [⟨w,(iso.function.bound_l wmap).1⟩,⟨X,(iso.function.bound_l Xmap).1⟩,⟨h,hh⟩].get i,
      fun _ => ⟨S,sH⟩⟩
  let η : Env (rt_model_l T tn) 3 :=
    ⟨fun i => [⟨w',(iso.function.bound_l wmap).2⟩,⟨X',(iso.function.bound_l Xmap).2⟩,⟨h',hh'⟩].get i,
      fun _ => ⟨S,sT⟩⟩
  have map : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val L :=
    Fin.cases wmap (Fin.cases Xmap (Fin.cases hmap (fun i => i.elim0)))
  let ρM := image_env_l Subtype.val (image_env_l inc ρ)
  let ηM := image_env_l Subtype.val η
  have readU : Formula.satisfies ρM ghSlideFnMatrix ↔ Fn0_d w X h :=
    fn0_sat_l Z.1 ρM (.bound 0) (.bound 1) (.bound 2)
  have readT : Formula.satisfies ηM ghSlideFnMatrix ↔ Fn0_d w' X' h' :=
    fn0_sat_l Z.1 ηM (.bound 0) (.bound 1) (.bound 2)
  have carry := gh_sliding_delta_through_collapse Z lim trS up sU sub sH ghSlideFnMatrix
    gh_slide_fn_matrix_closed gh_slide_fn_matrix_delta cover iso tt sT ρ η map
  have fn : Fn0_d w X h ↔ Fn0_d w' X' h' := readU.symm.trans (carry.trans readT)
  have link : M.mem h' E' ↔ M.mem h E := (iso.member h E h' E' hmap Emap).symm
  exact link.trans ((assign.2 h (sub h hh)).trans
    ⟨fun a => fn0_function_l K (fn.mp (fn0_of_function_l K a)),
      fun a => fn0_function_l K (fn.mpr (fn0_of_function_l K a))⟩)

#print axioms gh_sliding_delta_agreement
#print axioms gh_sliding_rank_collapse
#print axioms gh_sliding_assignments_collapse
end UltimateL.Intro.RankMarker
