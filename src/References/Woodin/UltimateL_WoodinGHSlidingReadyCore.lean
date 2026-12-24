import UltimateL_WoodinGHSlidingStability

/-! The two Jensen closure clauses of Ready pass to the directed hull.
Only the positive existential consequences of each universal clause
are used as queries. In particular there is no assumption that an
entire lower stage satisfies Ready. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal
open UltimateL.Intro.Remark44.Bounded

private noncomputable def slOrd : Formula 1 1 := KP.ord0_m .newest
private def slEmpty : Formula 1 0 := .existsE (Formula.forallMem .newest .falsum)
private noncomputable def slSucc : Formula 1 1 := .existsE (KP.succ0_m .newest (.bound 1))
private noncomputable def slJa {n} (s a y : Term n) : Formula 1 n :=
  .existsE ((rc_value_s ja_op_s).matrix_m (fun _ => s.weaken) a.weaken y.weaken .newest)

private theorem slJa_closed {n} (s a y : Term n)
    (hs : s.freeSupport = []) (ha : a.freeSupport = []) (hy : y.freeSupport = []) :
    (slJa s a y).FreeClosed :=
  S1_binary.matrix_closed_l _ _ _ _ _ (fun _ => by simpa using hs) (by simpa using ha)
    (by simpa using hy) rfl

private theorem ja_positive {n} (s a y : Term n) : GhPositive (slJa s a y) := by
  refine .existsE (.bounded ?_)
  unfold S1_binary.matrix_m binary_pred_m pred_m
  exact (rc_value_s ja_op_s).matrix.delta0.bind_l _

private noncomputable def slValue : Formula 1 2 :=
  .existsE (slJa (.bound 1) (.bound 2) .newest)
private noncomputable def slCover : Formula 1 2 :=
  .existsE (.existsE (.conj (KP.ord0_m (.bound 1))
    (.conj (slJa (.bound 2) (.bound 1) .newest) (.mem (.bound 3) .newest))))

private theorem slOrd_closed : slOrd.FreeClosed := KP.ord0_m_freeClosed _ rfl
private theorem slEmpty_closed : slEmpty.FreeClosed := ⟨⟨rfl,rfl⟩,trivial⟩
private theorem slSucc_closed : slSucc.FreeClosed := KP.succ0_m_freeClosed _ _ rfl rfl
private theorem slValue_closed : slValue.FreeClosed := slJa_closed _ _ _ rfl rfl rfl
private theorem slCover_closed : slCover.FreeClosed :=
  ⟨KP.ord0_m_freeClosed _ rfl,slJa_closed _ _ _ rfl rfl rfl,⟨rfl,rfl⟩⟩

private theorem slOrd_pos : GhPositive slOrd := .bounded (KP.ord0_delta_l _)
private theorem slEmpty_pos : GhPositive slEmpty := .existsE (.bounded (.forallMem _ .falsum))
private theorem slSucc_pos : GhPositive slSucc := .existsE (.bounded (KP.succ0_delta_l _ _))
private theorem slValue_pos : GhPositive slValue := .existsE (ja_positive ..)
private theorem slCover_pos : GhPositive slCover :=
  .existsE (.existsE (.conj (.bounded (KP.ord0_delta_l _)) (.conj (ja_positive ..) (.bounded (.mem _ _)))))

noncomputable def ghSlidingReadyQueries : Lr_family :=
  ⟨2,ghDiffQuery⟩ ::
    (ghPureQueries slOrd slOrd_closed ++ (ghPureQueries slEmpty slEmpty_closed ++
      (ghPureQueries slSucc slSucc_closed ++ (ghPureQueries slValue slValue_closed ++
        ghPureQueries slCover slCover_closed))))

theorem gh_sliding_ready_pos (q) (h : q ∈ ghSlidingReadyQueries) : GhPositiveQuery q.2 := by
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨_,ghDiffQuery.code.closed,.bounded (.neg (.iff (.mem _ _) (.mem _ _))),
      fun _ ρ y => UnarySchema.denote_iff ghDiffQuery ρ y⟩
  simp only [List.mem_append] at h
  rcases h with o|e|s|v|c
  · exact gh_positive_queries_pos slOrd_pos slOrd_closed q o
  · exact gh_positive_queries_pos slEmpty_pos slEmpty_closed q e
  · exact gh_positive_queries_pos slSucc_pos slSucc_closed q s
  · exact gh_positive_queries_pos slValue_pos slValue_closed q v
  · exact gh_positive_queries_pos slCover_pos slCover_closed q c

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K₁" => ZF.models_kpi_l Z
variable {S U β H : M.Domain}

private theorem slOrd_sat (ex : Extensional M) (ρ : Env M 1) :
    Formula.satisfies ρ slOrd ↔ KP.Ord0_d (ρ.bound 0) := KP.ord0_native_sat_l ex ρ .newest

private theorem slEmpty_sat (ρ : Env M 0) :
    Formula.satisfies ρ slEmpty ↔ ∃ e, ∀ y, ¬ M.mem y e := by
  simp only [slEmpty,Formula.satisfies_exists_iff,Formula.satisfies_forallMem_iff,
    Formula.satisfies_falsum_iff]
  rfl

private theorem slSucc_sat (ex : Extensional M) (ρ : Env M 1) :
    Formula.satisfies ρ slSucc ↔ ∃ b, M.SuccessorOf b (ρ.bound 0) := by
  simp only [slSucc,Formula.satisfies_exists_iff,KP.succ0_sat_l ex]
  rfl

private theorem slJa_sat {n} (ρ : Env M n) (s a y : Term n) :
    Formula.satisfies ρ (slJa s a y) ↔ Relative.Ja_value_d (s.eval ρ) (a.eval ρ) (y.eval ρ) := by
  rw [slJa,Formula.satisfies_exists_iff]
  refine (exists_congr (fun w => ?_)).trans (S1_binary.sat_l (rc_value_s ja_op_s) _ _ _).symm
  simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using
    S1_binary.matrix_anchor_l (rc_value_s ja_op_s) (ρ.push w) (fun _ => s.weaken)
      a.weaken y.weaken .newest s.weaken

private theorem slValue_sat (ρ : Env M 2) :
    Formula.satisfies ρ slValue ↔ ∃ Y, Relative.Ja_value_d (ρ.bound 0) (ρ.bound 1) Y := by
  simp only [slValue,Formula.satisfies_exists_iff,slJa_sat]
  rfl

private theorem slCover_sat (ex : Extensional M) (ρ : Env M 2) :
    Formula.satisfies ρ slCover ↔ ∃ a Y, KP.Ord0_d a ∧ Relative.Ja_value_d (ρ.bound 0) a Y ∧ M.mem (ρ.bound 1) Y := by
  simp only [slCover,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    KP.ord0_native_sat_l ex,slJa_sat,Formula.satisfies_mem_iff]
  rfl

include Z in
set_option maxHeartbeats 2200000 in
theorem gh_sliding_ready_core
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lv : Ja_d S β U)
    (sU : M.mem S U) (ready : GhReadyAt (M := M) S U sU)
    (sub : M.MemberSubset H U) (sH : M.mem S H)
    (cover : GhSlidingQueryCover S β U H ghSlidingReadyQueries) :
    Mc_ext_d H ∧
      JensenReady_d (M := rt_model_l H ⟨⟨S,sH⟩⟩) ⟨S,sH⟩ ∧
      AllJensenValues_d (M := rt_model_l H ⟨⟨S,sH⟩⟩) ⟨S,sH⟩ := by
  let hn : Nonempty {y // M.mem y H} := ⟨⟨S,sH⟩⟩
  let un : Nonempty {y // M.mem y U} := ⟨⟨S,sU⟩⟩
  let L := rt_model_l H hn
  let N := rt_model_l U un
  let inc := ghHullInc sub hn un
  let s : L.Domain := ⟨S,sH⟩
  have tu := ja_transitive_l S K₁ trS lv.2
  have exU := rt_model_ext_l Z.1 tu un
  have all := gh_directed_query_hull sub sH sU cover fun q h =>
    gh_positive_query_stable Z (gh_sliding_ready_pos q h) lim trS lv sU
  have ext := gh_local_fragment_extensional Z sub hn un tu (fun q hq => by
    obtain rfl := List.mem_singleton.mp hq
    exact all _ (List.mem_cons_self ..))
  have exH : Extensional L := ⟨fun a b same => Subtype.ext
    (ext a.val a.property b.val b.property (fun y hy => same ⟨y,hy⟩))⟩
  have qo : GhHullQueries sub hn un (ghPureQueries slOrd slOrd_closed) :=
    fun q hq => all _ (List.mem_cons_of_mem _ (List.mem_append_left _ hq))
  have qe : GhHullQueries sub hn un (ghPureQueries slEmpty slEmpty_closed) :=
    fun q hq => all _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hq)))
  have qs : GhHullQueries sub hn un (ghPureQueries slSucc slSucc_closed) :=
    fun q hq => all _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ hq))))
  have qv : GhHullQueries sub hn un (ghPureQueries slValue slValue_closed) :=
    fun q hq => all _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ hq)))))
  have qc : GhHullQueries sub hn un (ghPureQueries slCover slCover_closed) :=
    fun q hq => all _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ hq)))))
  have ord (a : L.Domain) (h : KP.Ord0_d a) : KP.Ord0_d (inc a) := by
    let ρ : Env L 1 := ⟨fun _ => a,fun _ => s⟩
    have h₁ := (slOrd_sat exH ρ).mpr h
    exact (slOrd_sat exU (image_env_l inc ρ)).mp
      ((gh_local_fragment_agreement sub hn un slOrd slOrd_closed qo ρ).mp h₁)
  have empty : ∃ e : L.Domain, ∀ y, ¬ L.mem y e := by
    let ρ : Env L 0 := ⟨Fin.elim0,fun _ => s⟩
    exact (slEmpty_sat ρ).mp ((gh_local_fragment_agreement sub hn un slEmpty slEmpty_closed qe ρ).mpr
      ((slEmpty_sat (image_env_l inc ρ)).mpr ready.1.1))
  have succ (a : L.Domain) (h : KP.Ord0_d a) : ∃ b, L.SuccessorOf b a := by
    let ρ : Env L 1 := ⟨fun _ => a,fun _ => s⟩
    exact (slSucc_sat exH ρ).mp ((gh_local_fragment_agreement sub hn un slSucc slSucc_closed qs ρ).mpr
      ((slSucc_sat exU (image_env_l inc ρ)).mpr (ready.1.2.1 (inc a) (ord a h)).1))
  have val (t a : L.Domain) (h : KP.Ord0_d a) : ∃ y, Relative.Ja_value_d t a y := by
    let ρ : Env L 2 := ⟨fun i => [t,a].get i,fun _ => s⟩
    exact (slValue_sat ρ).mp ((gh_local_fragment_agreement sub hn un slValue slValue_closed qv ρ).mpr
      ((slValue_sat (image_env_l inc ρ)).mpr (ready.2.1.2 (inc t) (inc a) (ord a h))))
  have cover' (x : L.Domain) : ∃ a Y : L.Domain, KP.Ord0_d a ∧ Relative.Ja_value_d s a Y ∧ L.mem x Y := by
    let ρ : Env L 2 := ⟨fun i => [s,x].get i,fun _ => s⟩
    exact (slCover_sat exH ρ).mp ((gh_local_fragment_agreement sub hn un slCover slCover_closed qc ρ).mpr
      ((slCover_sat exU (image_env_l inc ρ)).mpr (ready.1.2.2 (inc x))))
  exact ⟨ext,⟨empty,fun a oa => ⟨succ a oa,val s a oa⟩,cover'⟩,⟨rfl,val⟩⟩

#print axioms gh_sliding_ready_pos
#print axioms gh_sliding_ready_core
end UltimateL.Intro.RankMarker
