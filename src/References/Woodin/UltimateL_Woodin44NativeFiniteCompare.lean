import UltimateL_Woodin44ConeSupportCut
/-! Exact original-model comparison wherever either one of a pair
of true negative-section heights is finite. No height is returned,
nor is either of the two chosen old nodes required in the lower model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem cone_level_iff_rank_at_least {w Q H T R E K₀ y a S P n m d α G : M.Domain}
    (hw : M.IsOmega w) (words : Fseq_space_d J w w S) (sQ : Fseq_space_d J w Q H)
    (yf : Fn0_d w w y) (nw : M.mem n w) (dw : M.mem d w) (add : M.IsOrdinalAddition J m n d)
    (code : ConeWords Z w Q K₀ S a P) (core : GhActualLeftCore Z w Q H T R E K₀)
    (height : SectionHeight Z w Q K₀ y G) (word : Fn0_d n Q a) (aα : Rd_entry_d a α G) :
    ConeLive w P y m ↔ d=α ∨ M.mem d α := by
  obtain ⟨C,U,sec,edge,wr⟩ := height
  have ow := hw.isOrdinal K
  have nm := ZF.ordinalAddition_left_eq_or_mem Z J (ow.mem dw) add
  have mw := ZF.ordinalAddition_mem_omega Z J hw nw dw add
  constructor
  · intro live
    obtain ⟨b,bf,ab,through⟩ := cone_live_actual_branch Z hw words sQ yf mw code core sec live
    exact finite_section_rank_lower Z hw edge wr mw bf through nw nm word ab dw add aα
  · intro hi
    apply Classical.byContradiction
    intro dead
    have rootC := (wr.2.1 a).mpr ⟨α,aα⟩
    rcases Internal.omega_cases_l K hw dw with z|⟨f,fw,ds⟩
    · obtain rfl := (ZF.ordinalAddition_zero_iff Z J z).mp add
      exact dead ((cone_live_true_level Z hw words yf nw code sec).mpr ⟨a,rootC,word,fun _ => id⟩)
    · obtain ⟨l,la,ms⟩ := (ZF.ordinalAddition_successor_iff Z J (ow.mem fw) ds).mp add
      have lw := ZF.ordinalAddition_mem_omega Z J hw nw fw la
      have cap t (tc : M.mem t C) (at' : M.MemberSubset a t) :
          ∃ k, M.mem k w ∧ Fn0_d k Q t ∧ (k=l ∨ M.mem k l) := by
        obtain ⟨k,kw,tf,_⟩ := (sec.2 _ (sec.1 _ tc)).mp tc
        refine ⟨k,kw,tf,?_⟩
        rcases ow.compare_eq_l Z.1 kw mw with eq|lt|gt
        · subst k
          exact (dead ((cone_live_true_level Z hw words yf mw code sec).mpr ⟨t,tc,tf,at'⟩)).elim
        · rcases (ms k).mp lt with h|e
          · exact .inr h
          · exact .inl (Z.1.eq_of_same_members _ _ e)
        · exfalso
          have lk := (cone_live_true_level Z hw words yf kw code sec).mpr ⟨t,tc,tf,at'⟩
          obtain ⟨b,bf,ab,through⟩ := cone_live_actual_branch Z hw words sQ yf kw code core sec lk
          obtain ⟨h,hf,hr,_⟩ := ds_prefix_l J Z hw bf mw
          have hb := (ds_restrict_iff_l J hf bf.1).mp hr
          have ah := ds_prefix_mono_l J (fn0_function_l K word) hf.1
            ((ds_restrict_iff_l J (fn0_function_l K word) bf.1).mpr ab) hr
            (fun v vn => nm.elim (fun eq => eq ▸ vn) (fun lt => (ow.mem mw).transitive n lt v vn))
          have hC := through h m mw (.inr gt) (fn0_of_function_l K hf) hb
          exact dead ((cone_live_true_level Z hw words yf mw code sec).mpr ⟨h,hC,fn0_of_function_l K hf,ah⟩)
      have low := finite_section_rank_upper_cone Z hw sQ (fun h hc => ((core h).mp (sec.1 h hc)).1)
        edge wr lw cap nw word fw la aα
      have fd : M.mem f α := hi.elim (fun eq => eq ▸ ds.predecessor_mem)
        (fun lt => (wr.2.2 a α aα).1.transitive d lt f ds.predecessor_mem)
      exact low.elim (fun eq => KP.mem_irrefl_d K f (eq ▸ fd))
        (fun lt => KP.mem_irrefl_d K f ((ow.mem fw).transitive α lt f fd))

set_predicate ConeLevelsLe / coneLevelsLe_m (w n P P' y) in M :=
  ⟪∀ k ∈ w, (∀ i ∈ n, i ∈ k) → ConeLive(w,P,y,k) → ConeLive(w,P',y,k)⟫

theorem coneLevelsLe_delta {b} (w n P P' y : Term b) : (coneLevelsLe_m w n P P' y).IsDelta0 :=
  .forallMem _ (.imp (.forallMem _ (.mem ..)) (.imp (coneLive_delta ..) (coneLive_delta ..)))

theorem cone_levels_true_compare {w Q H T R E K₀ y a b S P P' n α β G : M.Domain}
    (hw : M.IsOmega w) (words : Fseq_space_d J w w S) (sQ : Fseq_space_d J w Q H)
    (yf : Fn0_d w w y) (nw : M.mem n w)
    (code : ConeWords Z w Q K₀ S a P) (code' : ConeWords Z w Q K₀ S b P')
    (core : GhActualLeftCore Z w Q H T R E K₀) (height : SectionHeight Z w Q K₀ y G)
    (word : Fn0_d n Q a) (word' : Fn0_d n Q b) (aα : Rd_entry_d a α G) (bβ : Rd_entry_d b β G)
    (fin : M.mem α w ∨ M.mem β w) :
    ConeLevelsLe w n P P' y ↔ α=β ∨ M.mem α β := by
  obtain ⟨C,U,sec,edge,wr⟩ := (id height)
  have ow := hw.isOrdinal K
  have reads d (dw : M.mem d w) m (add : M.IsOrdinalAddition J m n d) :=
    cone_level_iff_rank_at_least Z hw words sQ yf nw dw add code core height word aα
  have reads' d (dw : M.mem d w) m (add : M.IsOrdinalAddition J m n d) :=
    cone_level_iff_rank_at_least Z hw words sQ yf nw dw add code' core height word' bβ
  have test (levels : ConeLevelsLe w n P P' y) d (dw : M.mem d w) (da : d=α ∨ M.mem d α) :
      d=β ∨ M.mem d β := by
    obtain ⟨m,add,_⟩ := ZF.ordinalAddition_existsUnique Z J n (ow.mem dw)
    have mw := ZF.ordinalAddition_mem_omega Z J hw nw dw add
    have nm := ZF.ordinalAddition_left_eq_or_mem Z J (ow.mem dw) add
    exact (reads' d dw m add).mp (levels m mw
      (fun i h => nm.elim (fun eq => eq ▸ h) (fun lt => (ow.mem mw).transitive n lt i h))
      ((reads d dw m add).mpr da))
  constructor
  · intro levels
    rcases fin with aw|bw
    · exact test levels _ aw (.inl rfl)
    · rcases KP.ordinal_trichotomy_l K (wr.2.2 a α aα).1 (wr.2.2 b β bβ).1 with eq|lt|gt
      · exact .inl eq
      · exact .inr lt
      · obtain ⟨d,ds,dw⟩ := hw.1.2 β bw
        have da : d=α ∨ M.mem d α := by
          rcases KP.ordinal_trichotomy_l K (ow.mem dw) (wr.2.2 a α aα).1 with eq|lt|he
          · exact .inl eq
          · exact .inr lt
          · rcases (ds α).mp he with ab|eq
            · exact (KP.mem_irrefl_d K β ((wr.2.2 b β bβ).1.transitive α ab β gt)).elim
            · exact (KP.mem_irrefl_d K β ((Z.1.eq_of_same_members _ _ eq) ▸ gt)).elim
        have db := test levels _ dw da
        exact db.elim (fun eq => (KP.mem_irrefl_d K β (eq ▸ ds.predecessor_mem)).elim)
          (fun lt => (KP.mem_irrefl_d K β ((wr.2.2 b β bβ).1.transitive d lt β ds.predecessor_mem)).elim)
  · intro ab m mw nsub live
    have nm : n=m ∨ M.mem n m := by
      rcases ow.compare_eq_l Z.1 nw mw with eq|lt|gt
      · exact .inl eq
      · exact .inr lt
      · exact (KP.mem_irrefl_d K m (nsub m gt)).elim
    obtain ⟨d,dw,add⟩ := section_finite_remainder Z hw nw mw nm
    exact (reads' _ dw _ add).mpr (((reads _ dw _ add).mp live).elim
      (fun eq => eq.symm ▸ ab)
      (fun lt => .inr (ab.elim (fun eq => eq ▸ lt) (fun gt => (wr.2.2 b β bβ).1.transitive α gt d lt))))

include Z in
theorem cone_original_level_table {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
    (w n P P' R : L.Domain) : ∃ C : L.Domain, ∀ y, L.mem y R →
      (L.mem y C ↔ ConeLevelsLe (e.map w) (e.map n) (e.map P) (e.map P') (e.map y)) := by
  obtainₛ C,read := ⟪y ∈ R | ConeLevelsLe(w,n,P,P',y)⟫
  refine ⟨C,fun y yr => (read y).trans ((and_iff_right yr).trans ?_)⟩
  let v : Env L 5 := ⟨fun i => [w,n,P,P',y].get i,fun _ => y⟩
  exact (coneLevelsLe_sat_l W.1 v (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l e.map e.inj e.full (coneLevelsLe_delta ..) v).trans
      (coneLevelsLe_sat_l Z.1 (image_env_l e.map v) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

#print axioms cone_level_iff_rank_at_least
#print axioms cone_levels_true_compare
#print axioms cone_original_level_table
end UltimateL.Intro.RankMarker