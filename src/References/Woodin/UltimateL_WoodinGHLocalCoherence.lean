import UltimateL_WoodinGHLocalMaps

/-! Every pair of finite stages projects, even on a branch where
the tower has no complete lift. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q κ F p I C L D H x W G S : M.Domain}
  (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
  (weak : GhWeakPartition Z ω κ) (ord : M.IsOrdinal P) (pk : M.mem P κ)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
  (sources : ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω P Q H κ s X)
  (maps : ∀ s f, Rd_entry_d s f D ↔ M.mem s I ∧ GhMapOf (M := M) ω P Q H κ F p s f)


variable {n s M₀ F₀ : M.Domain} (data : GhAssignments Z ω κ p I L D)
    (xf : Fn0_d ω ω x)
    (table : ∀ s V, Rd_entry_d s V F₀ ↔ M.mem s I ∧ GhClubRow (M := M) ω κ p L D s V)
    (read : ∀ n V, Rd_entry_d n V M₀ ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x F₀ n V)

include hw wk reg index tab alpha sources maps data in
theorem gh_local_stage {V : M.Domain} (sf : Fn0_d n ω s)
    (row : GhClubRow (M := M) ω κ p L D s V) :
    ∃ A R X f Y, GhStage (M := M) ω P Q H κ n s A R X ∧
      GhEncoder (M := M) ω P κ F p n s A X f ∧ Rq_words_d n p Y ∧ Fn0_d X Y f ∧
      GhClubImage (M := M) κ X Y f V ∧ Maximal_d (ℳ := M) Y V := by
  obtain ⟨Y,yw,v,_⟩ := gh_club_row_measure Z hw wk reg data sf row
  obtain ⟨m,_,X,t,Y',sm,sa,st,yw',left⟩ := row
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K sm).2.1
  obtain rfl := Z.1.eq_of_same_members Y Y' fun a => (yw a).trans (yw' a).symm
  obtain ⟨_,i,iw,si,A,R,h⟩ := (sources s X).mp sa
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K sf).2.1 (fn0_function_l K si).2.1
  have ow := hw.isOrdinal K
  obtain ⟨g,gf,enc⟩ := gh_encoder Z wk index tab alpha sf (ow.transitive n iw) (ow.mem iw) h.2.2 yw
  obtain rfl := gh_stage_map Z h sf ((maps s t).mp st).2 enc
  exact ⟨A,R,X,t,Y,h,enc,yw,gf,left,v⟩

include hw wk reg index tab alpha sources maps data xf table read in
set_option maxHeartbeats 500000 in
theorem gh_local_coherent : Td_coherent_tower_d p M₀ := by
  intro n m W V nw mv nm
  obtain ⟨no,s,sf,sx,sw⟩ := (read n W).mp nw
  obtain ⟨_,t,tf,tx,tv⟩ := (read m V).mp mv
  have st := gh_word_cut Z sf tf (fn0_function_l K xf).1 sx tx nm
  obtain ⟨A,R,X,f,Y,h,enc,yw,ff,image,v⟩ :=
    gh_local_stage Z hw wk reg index tab alpha sources maps data tf ((table t V).mp tv).2
  obtain ⟨B,R',X',g,Y',k,res,bw,gf,left,w⟩ :=
    gh_local_stage Z hw wk reg index tab alpha sources maps data sf ((table s W).mp sw).2
  apply gh_image_projects Z ff nm bw yw left image w v
  intro c _ a ax ac b ab
  obtain ⟨ea,same⟩ := gh_carrier_cut Z h.1 ((hw.isOrdinal K).mem no) nm tf sf st k.1
  obtain ⟨d,gd,dc,values⟩ := gh_restrict_correct Z h.2.1 k.2.1 ea ((h.2.2 a).mp ax) ac
  have dx := (k.2.2 d).mpr gd
  obtain ⟨r,rb,dr⟩ := gf.2.1 d dx
  exact ⟨d,r,dx,dc,dr,rb,gh_encoding_restrict Z ((gh_encoder_read Z enc).mp ab).2
    nm st same values ((gh_encoder_read Z res).mp dr).2⟩

#print axioms gh_local_stage
#print axioms gh_local_coherent
end UltimateL.Intro.RankMarker
