import UltimateL_WoodinGHRichAnswers

/-! For a small ordinal each answer can extend any occurrence
of the other at the same code, forcing strict growth. For a large
ordinal the next occurrence can exceed any given countable bound. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w q x y : M.Domain} (hw : M.IsOmega w) (φ : Formula 1 2)

def GhRichNext (w q x y : M.Domain) : Prop :=
  ∀ B α U D, Kh_counted_d w B → M.TransitiveSet B → Rd_closed_d B →
    GhCutFrame Z B w q x α U D →
      ∃ C V E, Kh_counted_d w C ∧ M.TransitiveSet C ∧ M.mem B C ∧ Rd_closed_d C ∧
        GhCutFrame Z C w q y α V E ∧ GhMovePoint (M:=M) φ C q y ∧
        GhRichGrowth (M:=M) B C U V

include hw in
theorem gh_rich_next (qh : Kh_counted_d w q) (ne : y ≠ x)
    (ans : GhRichAnswers (M:=M) φ w q y) : GhRichNext Z φ w q x y := by
  intro B α U D bh tb rb frame
  obtain ⟨C,r,ch,tc,bc,wc,_,_,eq,_,rc,hit,test⟩ := ans B bh
  obtain rfl := eq qh
  obtain ⟨β,V,E,second⟩ := (gh_cut_frames Z tc rc hw wc).mp hit
  obtain ⟨e,grow⟩ := gh_rich_change Z hw tb rb tc rc (tc B bc) frame second ne
  obtain rfl := e
  exact ⟨C,V,E,ch,tc,bc,rc,second,test,grow⟩

def GhRichUnbounded (w y : M.Domain) : Prop :=
  ∀ a, Kh_counted_d w a → ∀ δ, M.IsOrdinal δ → M.CardinalLessOrEqual J δ w →
    ∃ C r, Kh_counted_d w C ∧ M.TransitiveSet C ∧ M.mem a C ∧ M.mem w C ∧
      M.IsOrdinal r ∧ M.mem δ r ∧ Rd_closed_d C ∧
      GhFixedHit (M:=M) C r y ∧ GhMovePoint (M:=M) φ C r y

include hw in
theorem gh_rich_unbounded (oq : M.IsOrdinal q) (big : ¬ Kh_counted_d w q)
    (ans : GhRichAnswers (M:=M) φ w q y) : GhRichUnbounded Z φ w y := by
  intro a ah δ od sd
  have dh := gh_counted_subset Z hw od.transitive sd (show M.MemberSubset δ δ from fun _ => id)
  have dq : M.mem δ q := by
    rcases KP.ordinal_trichotomy_l K od oq with eq|lt|gt
    · exact (big (eq ▸ dh)).elim
    · exact lt
    exact (big (gh_hc_trans δ dh q gt)).elim
  obtain ⟨P,ph,pack⟩ := gh_hc_family Z hw (fun i : Fin 2 => [a,δ].get i)
    (Fin.cases ah (Fin.cases dh (fun i => i.elim0)))
  obtain ⟨C,r,ch,tc,pc,wc,ord,_,_,trace,rd,hit,test⟩ := ans P ph
  exact ⟨C,r,ch,tc,tc P pc a (pack 0),wc,ord,(trace δ (pack 1)).mpr dq,rd,hit,test⟩

#print axioms gh_rich_next
#print axioms gh_rich_unbounded
end UltimateL.Intro.RankMarker
