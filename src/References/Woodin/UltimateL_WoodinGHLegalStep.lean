import UltimateL_WoodinGHRankCost
import UltimateL_SteelInternalTowerTree
import YesMetaZFC.SetTheory.Combinatorics.SequenceTree

/-! Extending a legal finite play requires only a new active row
and projection to the previous one. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D U V W P Q T X Y S L G A B C I F E N n m i x y a b α β κ δ q u v f g h k r s d c : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
    (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
    (xs : Rq_words_d n P X) (af : Fn0_d D X α) (left : Ed_push_d (M := M) D X U α V)
    (ys : Rq_words_d m P Y) (bf : Fn0_d D Y β) (right : Ed_push_d (M := M) D Y U β W)
variable {θ H t l z j o J₀ p K₀ : M.Domain}
    (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf m n)
    (idx : Fseq_space_d J w w I)

include Z in
theorem gh_play_append (on' : M.IsOrdinal n) (suc : M.SuccessorOf m n)
    (tf : Fn0_d n P t) (ip : M.mem i P) :
    ∃ u, Fn0_d m P u ∧ M.MemberSubset t u ∧ Rd_entry_d n i u := by
  have f := fn0_function_l K tf
  obtain ⟨u,uf,read⟩ := Combinatorics.tr_append_l J K on' suc f ip
  refine ⟨u,fn0_of_function_l K uf,?_,(read n i).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro d dt
  obtain ⟨r,a,h⟩ := f.1.1 d dt
  obtain ⟨e,he,eu⟩ := (read r a).mpr (.inl ⟨d,h,dt⟩)
  exact J.unique he h ▸ eu

include Z hw nw suc in
theorem gh_prior_or_last (iw : M.mem i w) (im : M.MemberSubset i m) :
    M.MemberSubset i n ∨ i = m := by
  rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem nw) with rfl|lt|gt
  · exact .inl (fun _ h => h)
  · exact .inl (((hw.isOrdinal K).mem nw).transitive.memberSubset lt)
  · refine .inr (Z.1.eq_of_same_members i m fun k => ⟨im k,?_⟩)
    intro km
    rcases (suc k).mp km with kn|eq
    · exact ((hw.isOrdinal K).mem iw).transitive n gt k kn
    · exact (Z.1.eq_of_same_members k n eq).symm ▸ gt

include Z hw nw suc in
set_option maxHeartbeats 1000000 in
theorem gh_legal_step (ff : Fn0_d I E F)
    (tf : Fn0_d n w t) (uf : Fn0_d m w u) (tu : M.MemberSubset t u)
    (tv : Rd_entry_d t V F) (uw : Rd_entry_d u W F)
    (legal : GhLegalHistory (M := M) w P Q T x F n t)
    (proj : Rq_project_at_d P n m V W) (sf : Fn0_d m w s) (sx : M.MemberSubset s x)
    (active : GhActive (M := M) m P Q T s W) :
    GhLegalHistory (M := M) w P Q T x F m u := by
  have old := (legal n nw (fun _ h => h) t V tf (fun _ h => h) tv).2
  have nm : M.MemberSubset n m := fun k h => (suc k).mpr (.inl h)
  have sub {i r} (rf : Fn0_d i w r) (ru : M.MemberSubset r u) (le : M.MemberSubset i n) :=
    gh_word_cut Z rf tf (fn0_function_l K uf).1 ru tu le
  have last {r A} (rf : Fn0_d m w r) (ru : M.MemberSubset r u) (ra : Rd_entry_d r A F) :
      r = u ∧ A = W := by
    obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K rf) (fn0_function_l K uf).1).mpr ru).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K uf) (fn0_function_l K uf).1).mpr (fun _ h => h))
    exact ⟨rfl,(fn0_function_l K ff).1.2 _ _ _ ra uw⟩
  intro i iw im r A rf ru ra
  rcases gh_prior_or_last Z hw nw suc iw im with le|eq
  · exact legal i iw le r A rf (sub rf ru le) ra
  subst i
  obtain ⟨rfl,rfl⟩ := last rf ru ra
  refine ⟨⟨s,sf,sx,active⟩,?_⟩
  intro j jw jm v B vf vr vb
  rcases gh_prior_or_last Z hw nw suc jw jm with le|eq
  · exact rq_project_at_trans Z le nm (old j jw le v B vf (sub vf vr le) vb) proj
  subst j
  obtain ⟨rfl,rfl⟩ := last vf vr vb
  exact rq_project_at_refl Z

#print axioms gh_play_append
#print axioms gh_prior_or_last
#print axioms gh_legal_step
end UltimateL.Intro.RankMarker
