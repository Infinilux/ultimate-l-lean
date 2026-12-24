import UltimateL_WoodinGHOrdinalGameSafety

/-! Canonicity facts for the internal safety attractor used by the closed
game lemma. Its unique ranked *domain* is not a supplied hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_safety_rank_domain_inclusion {H α E : M.Domain}
    (G G' : GhSafetySolution (M:=M) H α E)
    {s : M.Domain} (hit : ∃ i, Rd_entry_d s i G.D) :
    ∃ j, Rd_entry_d s j G'.D := by
  apply Classical.byContradiction
  intro no
  let D := G.D
  let D' := G'.D
  let δ := G.δ
  let δ' := G'.δ
  obtainₛ Y,law := ⟪i ∈ δ | ∃ t ∈ H, rd_entry0_sat_l(t,i,D) ∧
    (∀ j ∈ δ', ¬ rd_entry0_sat_l(t,j,D'))⟫
  obtain ⟨i,si⟩ := hit
  obtain ⟨sh,iδ⟩ := G.bounds s i si
  have iy := (law i).mpr ⟨iδ,s,sh,si,fun k _ sk => no ⟨k,sk⟩⟩
  obtain ⟨j,jy,min⟩ := KP.mem_minimal_exists_d K ⟨i,iy⟩
  obtain ⟨_,t,th,tj,tn⟩ := (law j).mp jy
  obtain ⟨a,aa,ta⟩ := G.moves.2.1 t th
  obtain ⟨u,uh,tu,un⟩ := G'.live t th
    (fun ⟨k,tk⟩ => tn k (G'.bounds t k tk).2 tk) a aa
  obtain ⟨k,kj,uk⟩ := G.down t a ta j tj u uh tu
  exact min k ((law k).mpr ⟨(G.bounds u k uk).2,u,uh,uk,fun l _ ul => un ⟨l,ul⟩⟩) kj

include Z in
theorem gh_safety_rank_domain_unique {H α E : M.Domain}
    (G G' : GhSafetySolution (M:=M) H α E) (s : M.Domain) :
    (∃ i, Rd_entry_d s i G.D) ↔ ∃ j, Rd_entry_d s j G'.D :=
  ⟨gh_safety_rank_domain_inclusion Z G G',gh_safety_rank_domain_inclusion Z G' G⟩

include Z in
theorem gh_safety_first_empty {H α E S δ P : M.Domain}
    (pow : M.IsPowerSetOf P H) (hart : M.IsHartogsNumber J δ P)
    (seq : M.IsRecursiveSequence J (GhSafetyLayer (M:=M) H α E) S δ) :
    ∃ k, M.mem k δ ∧ (¬ ∃ z, GhAtStage (M:=M) S z k) ∧
      ∀ i, M.mem i k → ∃ z, GhAtStage (M:=M) S z i := by
  obtain ⟨j,jδ,empty⟩ := gh_safety_gap Z seq pow hart
  obtainₛ B,read := ⟪i ∈ δ | ¬ ∃ z, GhAtStage(S,z,i)⟫
  obtain ⟨k,kb,min⟩ := KP.mem_minimal_exists_d K ⟨j,(read j).mpr ⟨jδ,empty⟩⟩
  obtain ⟨kδ,stop⟩ := (read k).mp kb
  exact ⟨k,kδ,stop,fun i ik => Classical.byContradiction fun no =>
    min i ((read i).mpr ⟨hart.1.transitive k kδ i ik,no⟩) ik⟩

include Z in
/-- Set-coded first-entry ranks, computed by the internally first empty
stage of the actual ZF recursion. Multiple witnesses for a position's
rank cannot give two different ordinals in this chart. -/
theorem gh_safety_first_entry_chart (H α E : M.Domain) :
    ∃ P δ S k D, M.IsPowerSetOf P H ∧ M.IsHartogsNumber J δ P ∧
      M.IsRecursiveSequence J (GhSafetyLayer (M:=M) H α E) S δ ∧ M.mem k δ ∧
      (¬ ∃ z, GhAtStage (M:=M) S z k) ∧ (∀ i, M.mem i k → ∃ z, GhAtStage (M:=M) S z i) ∧
      GhPrior (M:=M) H S k D ∧ (∀ z i j, Rd_entry_d z i D → Rd_entry_d z j D → i = j) := by
  obtainₛ P,pow := ⟪𝒫(H)⟫
  obtain ⟨δ,hart⟩ := ZF.exists_hartogsNumber Z J P
  obtain ⟨S,seq⟩ := gh_safety_layers Z H α E hart.1
  obtain ⟨k,kδ,stop,before⟩ := gh_safety_first_empty Z pow hart seq
  obtain ⟨D,prior⟩ := gh_prior_exists Z H S k
  refine ⟨P,δ,S,k,D,pow,hart,seq,kδ,stop,before,prior,?_⟩
  intro z i j zi zj
  obtain ⟨_,ik,si⟩ := (gh_prior_read Z prior).mp zi
  obtain ⟨_,jk,sj⟩ := (gh_prior_read Z prior).mp zj
  exact gh_safety_rank_unique Z seq (hart.1.transitive k kδ i ik)
    (hart.1.transitive k kδ j jk) si sj

/-- First-order presentation of the actual safety solution data. The
quantifiers over D and τ below therefore range over the sets of M. -/
set_predicate GhSafetyData / ghSafetyData_m (H α E δ D τ) in M :=
  ⟪KP.ord0_sat_l(δ) ∧ (∀ s i, rd_entry0_sat_l(s,i,D) → s ∈ H ∧ i ∈ δ) ∧
    Fn0_d(H,α,τ) ∧ (∀ s a, rd_entry0_sat_l(s,a,τ) → GhSafetyReply(H,E,D,s,a)) ∧
    (∀ s ∈ H, (∀ i ∈ δ, ¬ rd_entry0_sat_l(s,i,D)) → ∀ a ∈ α,
      ∃ t ∈ H, GhSafetyEdge(E,s,a,t) ∧ (∀ j ∈ δ, ¬ rd_entry0_sat_l(t,j,D)))⟫

set_predicate GhSafetyRankAt / ghSafetyRankAt_m (H α E s i) in M :=
  ⟪∃ δ D τ, GhSafetyData(H,α,E,δ,D,τ) ∧ rd_entry0_sat_l(s,i,D)⟫

set_predicate GhSafetyLeastRank / ghSafetyLeastRank_m (H α E s i) in M :=
  ⟪GhSafetyRankAt(H,α,E,s,i) ∧ ∀ j ∈ i, ¬ GhSafetyRankAt(H,α,E,s,j)⟫

set_predicate GhSafetyCanonical / ghSafetyCanonical_m (H α E R) in M :=
  ⟪∀ p, p ∈ R ↔ ∃ s i, kpair0_sat_l(p,s,i) ∧ GhSafetyLeastRank(H,α,E,s,i)⟫

def gh_safety_data_solution {H α E δ D τ : M.Domain} (h : GhSafetyData (M:=M) H α E δ D τ) :
    GhSafetySolution (M:=M) H α E :=
  ⟨δ,D,τ,h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun s sh no a aa =>
    let ⟨t,th,st,tn⟩ := h.2.2.2.2 s sh (fun i _ si => no ⟨i,si⟩) a aa
    ⟨t,th,st,fun ⟨j,tj⟩ => tn j (h.2.1 t j tj).2 tj⟩⟩

theorem gh_safety_data_of_solution {H α E : M.Domain} (G : GhSafetySolution (M:=M) H α E) :
    GhSafetyData (M:=M) H α E G.δ G.D G.τ := by
  refine ⟨G.ord,G.bounds,G.moves,G.down,?_⟩
  intro s sh sn a aa
  obtain ⟨t,th,st,tn⟩ := G.live s sh (fun ⟨i,si⟩ => sn i (G.bounds s i si).2 si) a aa
  exact ⟨t,th,st,fun j _ tj => tn ⟨j,tj⟩⟩

theorem gh_safety_rank_at_ord {H α E s i : M.Domain} (h : GhSafetyRankAt (M:=M) H α E s i) :
    M.IsOrdinal i := by
  obtain ⟨_,_,_,d,si⟩ := h
  exact d.1.mem (d.2.1 s i si).2

include Z in
theorem gh_safety_least_rank_unique {H α E s i j : M.Domain}
    (hi : GhSafetyLeastRank (M:=M) H α E s i) (hj : GhSafetyLeastRank (M:=M) H α E s j) :
    i = j := by
  rcases KP.ordinal_trichotomy_l K (gh_safety_rank_at_ord hi.1) (gh_safety_rank_at_ord hj.1)
    with eq|ij|ji
  · exact eq
  · exact (hj.2 i ij hi.1).elim
  · exact (hi.2 j ji hj.1).elim

include Z in
theorem gh_safety_least_rank_exists {H α E s : M.Domain} (G : GhSafetySolution (M:=M) H α E)
    (hit : ∃ i, Rd_entry_d s i G.D) : ∃ i, GhSafetyLeastRank (M:=M) H α E s i := by
  let δ := G.δ
  obtainₛ B,read := ⟪i ∈ δ | GhSafetyRankAt(H,α,E,s,i)⟫
  obtain ⟨i,si⟩ := hit
  have ib := (read i).mpr ⟨(G.bounds s i si).2,G.δ,G.D,G.τ,gh_safety_data_of_solution G,si⟩
  obtain ⟨j,jb,min⟩ := KP.mem_minimal_exists_d K ⟨i,ib⟩
  obtain ⟨jδ,rank⟩ := (read j).mp jb
  exact ⟨j,rank,fun k kj hit' => min k ((read k).mpr ⟨G.ord.transitive j jδ k kj,hit'⟩) kj⟩

include Z in
theorem gh_safety_least_rank_bounded {H α E s i : M.Domain} (G : GhSafetySolution (M:=M) H α E)
    (least : GhSafetyLeastRank (M:=M) H α E s i) : M.mem s H ∧ M.mem i G.δ := by
  obtain ⟨δ,D,τ,d,si⟩ := least.1
  let G' := gh_safety_data_solution d
  obtain ⟨j,sj⟩ := gh_safety_rank_domain_inclusion Z G' G (s:=s) ⟨i,si⟩
  obtain ⟨sh,jδ⟩ := G.bounds s j sj
  refine ⟨sh,?_⟩
  rcases KP.ordinal_trichotomy_l K (gh_safety_rank_at_ord least.1) (G.ord.mem jδ) with eq|ij|ji
  · exact eq.symm ▸ jδ
  · exact G.ord.transitive j jδ i ij
  · exact (least.2 j ji ⟨G.δ,G.D,G.τ,gh_safety_data_of_solution G,sj⟩).elim

include Z in
theorem gh_safety_canonical_exists {H α E : M.Domain} (G : GhSafetySolution (M:=M) H α E) :
    ∃ R, GhSafetyCanonical (M:=M) H α E R := by
  let δ := G.δ
  obtainₛ B,prod := ⟪H × δ⟫ using J
  obtainₛ R,read := ⟪p ∈ B | ∃ s i, kpair0_sat_l(p,s,i) ∧ GhSafetyLeastRank(H,α,E,s,i)⟫
  refine ⟨R,fun p => (read p).trans ⟨And.right,?_⟩⟩
  rintro ⟨s,i,ps,least⟩
  obtain ⟨sh,iδ⟩ := gh_safety_least_rank_bounded Z G least
  exact ⟨(prod p).mpr ⟨s,sh,i,iδ,ps⟩,s,i,ps,least⟩

include Z in
theorem gh_safety_canonical_unique {H α E R S : M.Domain}
    (h : GhSafetyCanonical (M:=M) H α E R) (k : GhSafetyCanonical (M:=M) H α E S) : R = S :=
  Z.1.eq_of_same_members R S fun p => (h p).trans (k p).symm

include Z in
theorem gh_safety_canonical_entry {H α E R s i : M.Domain} (h : GhSafetyCanonical (M:=M) H α E R) :
    Rd_entry_d s i R ↔ GhSafetyLeastRank (M:=M) H α E s i := by
  constructor
  · rintro ⟨p,ps,pr⟩
    obtain ⟨t,j,pt,least⟩ := (h p).mp pr
    obtain ⟨rfl,rfl⟩ := J.injective ps pt
    exact least
  · intro least
    obtain ⟨p,ps⟩ := J.total s i
    exact ⟨p,ps,(h p).mpr ⟨s,i,ps,least⟩⟩

include Z in
theorem gh_safety_canonical_has_rank {H α E R s : M.Domain}
    (G : GhSafetySolution (M:=M) H α E) (h : GhSafetyCanonical (M:=M) H α E R) :
    (∃ i, Rd_entry_d s i R) ↔ ∃ j, Rd_entry_d s j G.D := by
  constructor
  · rintro ⟨i,si⟩
    obtain ⟨δ,D,τ,d,si'⟩ := ((gh_safety_canonical_entry Z h).mp si).1
    exact gh_safety_rank_domain_inclusion Z (gh_safety_data_solution d) G (s:=s) ⟨i,si'⟩
  · intro hit
    obtain ⟨i,least⟩ := gh_safety_least_rank_exists Z G hit
    exact ⟨i,(gh_safety_canonical_entry Z h).mpr least⟩

include Z in
theorem gh_safety_canonical_rules {H α E R : M.Domain} (ne : ∃ a, M.mem a α)
    (G : GhSafetySolution (M:=M) H α E) (h : GhSafetyCanonical (M:=M) H α E R) :
    (∀ s, M.mem s H → ∃ a, M.mem a α ∧ GhSafetyReply (M:=M) H E R s a) ∧
      (∀ s, M.mem s H → (¬ ∃ i, Rd_entry_d s i R) →
        ∀ a, M.mem a α → ∃ t, M.mem t H ∧ GhSafetyEdge (M:=M) E s a t ∧ ¬ ∃ i, Rd_entry_d t i R) := by
  constructor
  · intro s sh
    by_cases hit : ∃ i, Rd_entry_d s i R
    · obtain ⟨i,si⟩ := hit
      have least := (gh_safety_canonical_entry Z h).mp si
      obtain ⟨δ,D,τ,d,si'⟩ := least.1
      let A := gh_safety_data_solution d
      obtain ⟨a,aa,sa⟩ := A.moves.2.1 s sh
      refine ⟨a,aa,?_⟩
      intro j sj t th st
      have eq : i = j := gh_safety_least_rank_unique Z least ((gh_safety_canonical_entry Z h).mp sj)
      subst j
      obtain ⟨k,kj,tk⟩ := A.down s a sa i si' t th st
      obtain ⟨l,least'⟩ := gh_safety_least_rank_exists Z A (s:=t) ⟨k,tk⟩
      have ord := gh_safety_rank_at_ord least.1
      have ko := A.ord.mem (A.bounds t k tk).2
      have lower : M.mem l i := by
        rcases KP.ordinal_trichotomy_l K (gh_safety_rank_at_ord least'.1) ko with eq|lk|kl
        · exact eq.symm ▸ kj
        · exact ord.transitive k kj l lk
        · exact (least'.2 k kl ⟨A.δ,A.D,A.τ,gh_safety_data_of_solution A,tk⟩).elim
      exact ⟨l,lower,(gh_safety_canonical_entry Z h).mpr least'⟩
    · obtain ⟨a,aa⟩ := ne
      exact ⟨a,aa,fun i si => (hit ⟨i,si⟩).elim⟩
  · intro s sh no a aa
    obtain ⟨t,th,st,tn⟩ := G.live s sh (fun r => no ((gh_safety_canonical_has_rank Z G h).mpr r)) a aa
    exact ⟨t,th,st,fun r => tn ((gh_safety_canonical_has_rank Z G h).mp r)⟩

#print axioms gh_safety_rank_domain_unique
#print axioms gh_safety_first_entry_chart
#print axioms gh_safety_canonical_exists
#print axioms gh_safety_canonical_rules
end UltimateL.Intro.RankMarker
